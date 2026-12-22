"""
The rig of the example of a browser: the display, the browser, the Playwright MCP
server and the application, started as the scripted run and the tests start them,
and stopped with everything they started.

  display   Xvfb on a free display (-displayfd), never one already in use
  browser   the file that TRIEL_BROWSER names, else the first of BROWSERS that
            exists, started on the display with --remote-debugging-port=0, a user
            data directory under the work folder and the SWITCHES that stop its
            own requests; its port is read from DevToolsActivePort there
  server    node PREFIX/node_modules/@playwright/mcp/cli.js --cdp-endpoint to that
            port, --output-dir under the work folder, its working folder under
            the work folder: one process, spoken to over stdio as an MCP client
            does (Server). Its environment is built here, not inherited: only
            the variables of SERVER_ENVIRONMENT (PATH, HOME, DISPLAY, LANG) and
            those whose names begin with TRIEL_ (marks and paths, no secret), as
            far as the process that holds the rig has them. So no variable
            PLAYWRIGHT_MCP_, from which the server reads its configuration (a
            file of secrets that replaces a typed text, another attribute of
            test ids, a configuration file), and no other variable that the
            server or Playwright reads reaches it, and it gets no other flag: it
            runs with its defaults, the server that the table PARAMS of
            browser_host.py was written for.
  app       app.py on 127.0.0.1 and a free port that it reports
PREFIX is TRIEL_BROWSER_PREFIX, else $HOME/.triel-browser (env/setup.sh installs
the pinned server there, outside the repository).

Every process is started in a session of its own (so in a process group of its
own) with a mark of this rig in its environment (TRIEL_BROWSER_RIG), and
Rig.close (also at exit, on SIGTERM and on SIGHUP) kills each group, waits for
it, and then kills every process that still carries the mark; after SIGKILL of
the process that holds the rig, processes may stay. Use it as a context manager,
or call close in a finally.

The browser keeps no state between runs: its profile is the folder
browser-profile under the work folder, emptied at each start.

The rig speaks to the debugging port of the browser with a small client of its
own (Cdp); it uses no name of browser_host.py.
"""
import atexit
import base64
import http.client
import json
import os
import queue
import re
import select
import shutil
import signal
import socket
import struct
import subprocess
import sys
import threading
import time
import uuid
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BROWSERS = ("/opt/pw-browsers/chromium", "/usr/bin/google-chrome", "/usr/bin/chromium",
            "/usr/bin/chromium-browser")
SWITCHES = ("--no-first-run", "--no-default-browser-check", "--disable-background-networking",
            "--disable-component-update", "--disable-sync", "--disable-default-apps",
            "--disable-domain-reliability", "--disable-client-side-phishing-detection",
            "--disable-breakpad", "--no-pings", "--metrics-recording-only",
            "--password-store=basic", "--use-mock-keychain",
            "--disable-features=Translate,OptimizationHints,MediaRouter,"
            "AutofillServerCommunication,CertificateTransparencyComponentUpdater",
            "--no-proxy-server", "--host-resolver-rules=MAP * ~NOTFOUND, EXCLUDE 127.0.0.1",
            "--window-position=0,0", "--window-size=1280,800")
SERVER_ENVIRONMENT = ("PATH", "HOME", "DISPLAY", "LANG")  # what the server gets of the
OURS = "TRIEL_"  # environment of the rig, and every variable whose name begins so
MARK = "TRIEL_BROWSER_RIG"
ESCAPES = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]|\x1b\][^\x07]*\x07")


def prefix():
    return Path(os.environ.get("TRIEL_BROWSER_PREFIX") or (Path.home() / ".triel-browser"))


def server_cli(pre=None):
    return Path(pre or prefix()) / "node_modules" / "@playwright" / "mcp" / "cli.js"


def browser_path():
    """TRIEL_BROWSER when it is set, else the first browser of BROWSERS that exists."""
    if os.environ.get("TRIEL_BROWSER"):
        return os.environ["TRIEL_BROWSER"]
    for b in BROWSERS:
        if os.path.exists(b):
            return b
    raise Failed("no browser: set TRIEL_BROWSER")


class Failed(RuntimeError):
    """A part of the rig did not start."""


class Server:
    """The Playwright MCP server as an MCP client speaks to it over stdio."""

    def __init__(self, proc):
        self.p, self.n, self.lines = proc, 0, queue.Queue()
        threading.Thread(target=self._read, daemon=True).start()
        self.init = self.request("initialize", {
            "protocolVersion": "2025-06-18", "capabilities": {},
            "clientInfo": {"name": "triel-browser", "version": "1"}}, timeout=60)
        if "result" not in self.init:
            raise Failed(f"the server did not initialize: {self.init}")
        self.send({"jsonrpc": "2.0", "method": "notifications/initialized"})

    def _read(self):
        for line in self.p.stdout:
            self.lines.put(line)
        self.lines.put(None)

    def send(self, msg):
        self.p.stdin.write(json.dumps(msg) + "\n")
        self.p.stdin.flush()

    def request(self, method, params, timeout=120):
        self.n += 1
        n = self.n
        self.send({"jsonrpc": "2.0", "id": n, "method": method, "params": params})
        end = time.monotonic() + timeout
        while True:
            try:
                line = self.lines.get(timeout=max(0.1, end - time.monotonic()))
            except queue.Empty:
                raise Failed(f"the server did not answer {method} within {timeout} s") from None
            if line is None:
                raise Failed(f"the server closed its output during {method}")
            try:
                m = json.loads(line)
            except ValueError:
                continue
            if "method" in m and "id" in m:  # a request of the server: none is expected
                self.send({"jsonrpc": "2.0", "id": m["id"],
                           "error": {"code": -32601, "message": "not supported"}})
            elif m.get("id") == n:
                return m

    def tools(self):
        return self.request("tools/list", {})["result"]["tools"]

    def call(self, name, arguments, timeout=120):
        """(text, error): the text of the answer, terminal escapes stripped, and
        whether the answer has isError true or is a JSON-RPC error."""
        m = self.request("tools/call", {"name": name, "arguments": arguments}, timeout=timeout)
        if "error" in m:
            return ESCAPES.sub("", json.dumps(m["error"])), True
        r = m.get("result") or {}
        text = "\n".join(c.get("text", "") for c in r.get("content", []) if isinstance(c, dict))
        return ESCAPES.sub("", text), bool(r.get("isError"))


class Cdp:
    """A client of the debugging port of the browser: one WebSocket to a target, for
    the commands of the Chrome DevTools Protocol."""

    def __init__(self, ws_url, timeout=30):
        hostport, _, path = ws_url[len("ws://"):].partition("/")
        host, _, port = hostport.rpartition(":")
        self.sock = socket.create_connection((host, int(port)), timeout=timeout)
        key = base64.b64encode(os.urandom(16)).decode()
        self.sock.sendall((f"GET /{path} HTTP/1.1\r\nHost: {hostport}\r\nUpgrade: websocket\r\n"
                           f"Connection: Upgrade\r\nSec-WebSocket-Key: {key}\r\n"
                           "Sec-WebSocket-Version: 13\r\n\r\n").encode())
        buf = b""
        while b"\r\n\r\n" not in buf:
            chunk = self.sock.recv(4096)
            if not chunk:
                raise Failed("the debugging port closed the connection")
            buf += chunk
        head, _, self.buf = buf.partition(b"\r\n\r\n")
        if b" 101 " not in head.split(b"\r\n")[0]:
            raise Failed("the debugging port refused the WebSocket")
        self.n = 0

    def _take(self, n):
        while len(self.buf) < n:
            chunk = self.sock.recv(65536)
            if not chunk:
                raise Failed("the debugging port closed the connection")
            self.buf += chunk
        out, self.buf = self.buf[:n], self.buf[n:]
        return out

    def _frame(self, op, payload):
        mask, n = os.urandom(4), len(payload)
        head = bytes([0x80 | op]) + (bytes([0x80 | n]) if n < 126 else
                                     bytes([0x80 | 126]) + struct.pack(">H", n) if n < 65536 else
                                     bytes([0x80 | 127]) + struct.pack(">Q", n))
        self.sock.sendall(head + mask + bytes(b ^ mask[i % 4] for i, b in enumerate(payload)))

    def _message(self):
        parts = []
        while True:
            b1, b2 = self._take(2)
            op, n = b1 & 0x0F, b2 & 0x7F
            if n == 126:
                n = struct.unpack(">H", self._take(2))[0]
            elif n == 127:
                n = struct.unpack(">Q", self._take(8))[0]
            data = self._take(n)
            if op == 9:  # a ping: answered
                self._frame(10, data)
            elif op == 8:
                raise Failed("the debugging port closed the WebSocket")
            elif op != 10:
                parts.append(data)
                if b1 & 0x80:
                    return json.loads(b"".join(parts).decode("utf-8"))

    def send(self, method, params=None):
        """The result of the command; Failed when the browser answers an error."""
        self.n += 1
        self._frame(1, json.dumps({"id": self.n, "method": method,
                                   "params": params or {}}).encode("utf-8"))
        while True:
            m = self._message()
            if m.get("id") == self.n:
                if "error" in m:
                    raise Failed(f"{method}: {m['error'].get('message')}")
                return m["result"]

    def close(self):
        try:
            self._frame(8, b"")
        except OSError:
            pass
        self.sock.close()


class Rig:
    def __init__(self, workdir, pre=None):
        self.mark = uuid.uuid4().hex
        self.work = Path(workdir).resolve()
        self.work.mkdir(parents=True, exist_ok=True)
        self.prefix = Path(pre) if pre else prefix()
        self.procs, self.display, self.port, self.server = [], None, None, None
        atexit.register(self.close)
        try:  # a signal that ends the process ends it through close (atexit)
            signal.signal(signal.SIGTERM, lambda *a: sys.exit(143))
            signal.signal(signal.SIGHUP, lambda *a: sys.exit(129))
        except ValueError:  # not the main thread
            pass

    def __enter__(self):
        return self

    def __exit__(self, *a):
        self.close()

    def _start(self, argv, env=None, built=False, **kw):
        """A process of the rig, in a session of its own, with the mark. With built
        its environment is built: SERVER_ENVIRONMENT and the variables OURS."""
        mine = {k: v for k, v in os.environ.items()
                if not built or k in SERVER_ENVIRONMENT or k.startswith(OURS)}
        p = subprocess.Popen([str(a) for a in argv], start_new_session=True,
                             env=dict(mine, **{MARK: self.mark}, **(env or {})), **kw)
        self.procs.append(p)
        return p

    def start_display(self):
        r, w = os.pipe()
        p = self._start(["Xvfb", "-displayfd", str(w), "-screen", "0", "1280x800x24",
                         "-nolisten", "tcp"], pass_fds=(w,),
                        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        os.close(w)
        got, end = b"", time.monotonic() + 30
        while not got.endswith(b"\n") and time.monotonic() < end and p.poll() is None:
            if select.select([r], [], [], 1)[0]:
                chunk = os.read(r, 64)
                if not chunk:
                    break
                got += chunk
        os.close(r)
        if not got.strip().isdigit():
            raise Failed(f"Xvfb gave no display (exit {p.poll()})")
        self.display = ":" + got.strip().decode()
        return self.display

    def start_browser(self):
        if self.display is None:
            self.start_display()
        prof = self.work / "browser-profile"
        shutil.rmtree(prof, ignore_errors=True)
        prof.mkdir(parents=True)
        argv = [browser_path()] + (["--no-sandbox"] if os.geteuid() == 0 else [])
        argv += ["--remote-debugging-port=0", f"--user-data-dir={prof}", *SWITCHES, "about:blank"]
        log = open(self.work / "browser.log", "w")
        p = self._start(argv, env={"DISPLAY": self.display}, stdout=log, stderr=log)
        port_file, end = prof / "DevToolsActivePort", time.monotonic() + 60
        while time.monotonic() < end:
            if port_file.exists():
                first = port_file.read_text().split("\n")[0].strip()
                if first.isdigit():
                    self.port = int(first)
                    return self.port
            if p.poll() is not None:
                raise Failed(f"the browser exited with {p.returncode} before it opened its "
                             "debugging port")
            time.sleep(0.1)
        raise Failed("the browser opened no debugging port within 60 s")

    def start_server(self):
        cli = server_cli(self.prefix)
        if not cli.is_file():
            raise Failed(f"the server is not installed: {cli} is missing (run env/setup.sh)")
        node = shutil.which("node")
        if node is None:
            raise Failed("node is not on PATH")
        home = self.work / "server"
        (home / "out").mkdir(parents=True, exist_ok=True)
        p = self._start([node, cli, "--cdp-endpoint", f"http://127.0.0.1:{self.port}",
                         "--output-dir", home / "out"], cwd=str(home), built=True,
                        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                        stderr=open(home / "server.log", "w"), text=True)
        self.server_process = p
        self.server = Server(p)
        return self.server

    def start_app(self, appdir, check_permit=None, extra=()):
        """app.py on a free port of 127.0.0.1: (process, port)."""
        Path(appdir).mkdir(parents=True, exist_ok=True)
        argv = [sys.executable, "-I", ROOT / "app.py", "--dir", appdir, "--port", "0"]
        if check_permit:
            argv += ["--check-permit", check_permit]
        p = self._start(argv + list(extra), stdout=subprocess.PIPE,
                        stderr=open(Path(appdir) / "app.log", "a"), text=True)
        line = p.stdout.readline()
        if not line.startswith("PORT "):
            raise Failed(f"the application did not start: {line!r}")
        return p, int(line.split()[1])

    # --- the browser, for the set-up of a run: never a call of the agent ------------------
    def _http(self, method, path):
        c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=30)
        try:
            c.request(method, path)
            return json.loads(c.getresponse().read().decode("utf-8") or "null")
        finally:
            c.close()

    def pages(self):
        return [t for t in self._http("GET", "/json/list") if t.get("type") == "page"]

    def open_page(self, url="about:blank"):
        """A new page of the browser (a second tab): its identifier."""
        return self._http("PUT", "/json/new?" + url)["id"]

    def close_page(self, ident):
        c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=30)
        try:
            c.request("GET", "/json/close/" + ident)
            c.getresponse().read()
        finally:
            c.close()
        end = time.monotonic() + 30
        while any(p["id"] == ident for p in self.pages()):  # the browser closes it a moment later
            if time.monotonic() > end:
                raise Failed(f"the page {ident} did not close")
            time.sleep(0.02)

    def evaluate(self, expression, world=None):
        """The value of the expression in the main world of the one page of the
        browser (a promise is awaited), or in a new isolated world named world."""
        page = self.pages()[0]
        ws = Cdp(page["webSocketDebuggerUrl"], 30)
        try:
            params = {"expression": expression, "awaitPromise": True, "returnByValue": True}
            if world:
                params["contextId"] = ws.send("Page.createIsolatedWorld", {
                    "frameId": page["id"], "worldName": world})["executionContextId"]
            got = ws.send("Runtime.evaluate", params)
            if "exceptionDetails" in got:
                raise Failed(f"the page raised: {json.dumps(got['exceptionDetails'])[:300]}")
            return got["result"].get("value")
        finally:
            ws.close()

    def load(self, url):
        """The one page of the browser shows url, loaded and drawn."""
        self.evaluate(f"location.href = {json.dumps(url)}; 0")
        end = time.monotonic() + 30
        while time.monotonic() < end:
            try:
                if self.evaluate("document.readyState === 'complete' && location.href === "
                                 f"{json.dumps(url)} && (window.ready ? window.ready.then(() => true)"
                                 " : true)"):
                    return
            except (Failed, OSError, KeyError):
                pass
            time.sleep(0.05)
        raise Failed(f"the page did not load {url}")

    def stop(self, p):
        try:
            os.killpg(p.pid, signal.SIGTERM)
        except OSError:
            pass
        try:
            p.wait(timeout=10)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except OSError:
                pass
            p.wait(timeout=10)
        if p in self.procs:
            self.procs.remove(p)

    def close(self):
        if self.server is not None:
            try:
                self.server.p.stdin.close()
            except OSError:
                pass
            self.server = None
        for p in reversed(list(self.procs)):
            self.stop(p)
        for pid in left(self.mark):  # a helper of the browser that left its group
            try:
                os.kill(pid, signal.SIGKILL)
            except OSError:
                pass


def left(mark):
    """The processes that carry the mark of a rig in their environment."""
    want, out = f"{MARK}={mark}".encode(), []
    for d in Path("/proc").iterdir():
        if d.name.isdigit() and int(d.name) != os.getpid():
            try:
                if want in (d / "environ").read_bytes().split(b"\0"):
                    out.append(int(d.name))
            except OSError:
                pass
    return out
