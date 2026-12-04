"""
The hash of an action, for approvals that name the action by a digest instead of
its input (README.md, "Approvals by hash"). Standard library only.

  jcs(value)
      The bytes of value in the JSON Canonicalization Scheme of RFC 8785, as UTF-8:
      object keys sorted by their UTF-16 code units, strings written as ECMAScript
      JSON.stringify writes them, numbers as ECMAScript Number::toString writes an
      IEEE 754 double, no white space. Raises NoHash for a value that JCS cannot
      write exactly: a float that is not finite, an integer outside the range
      -(2**53 - 1) to 2**53 - 1 of I-JSON (RFC 7493, section 2.2), which RFC 8785
      writes only by rounding it to the nearest double, so that two integers
      could share a digest (refused here, a departure from RFC 8785:
      such a call is held, never approved), a string or a key with a lone
      surrogate, a key that is not a string, a value that is not JSON (anything
      but dict, list, str, int, float, bool and None), or a value nested too deep.
  options(x)
      The option action_hash of host_options checked: {"over": "input",
      "tool_and_input" or "input_with_tool", "encoding": "hex", "base64url" or
      "sha256:hex"} and optionally "prefix": a string that is not empty,
      "tool_name": "full", "mcp" or an object that maps names of tools to texts
      that are not empty (not with "over": "input"), "nfc": "require";
      ValueError otherwise.
  action_hash(tool, tool_input, opts)
      The digest of the action under the checked options opts: SHA-256 of
      UTF-8(prefix) followed by JCS(a), with a the input ("over": "input"),
      {"tool": NAME, "input": tool_input} ("over": "tool_and_input"), or the
      input object with one more member "tool": NAME ("over": "input_with_tool";
      no digest when the input is not an object or already has a key "tool").
      NAME is the tool as the gate names it ("tool_name": "full", the default),
      with "tool_name": "mcp" the part after mcp__SERVER__ (SERVER up to the
      first "__"; no digest for a name not of that form), and with an object
      the text it maps the tool to (no digest for a tool it does not map).
      With "nfc": "require"
      every string of a, keys and values, must already be in Unicode NFC, or
      there is no digest: strings are never normalised. hex is 64 lowercase
      hexadecimal digits, base64url is 43 characters without padding, sha256:hex
      is "sha256:" and 64 lowercase hexadecimal digits. Raises NoHash when there
      is no digest.
  of_the_form(value, opts)
      True when value is a string of the form of the encoding of opts (for
      base64url, the one form whose unused bits are zero).
"""
import base64
import hashlib
import math
import re
import unicodedata

SAFE_INTEGER = 2 ** 53 - 1
OVER = ("input", "tool_and_input", "input_with_tool")
TOOL_NAMES = ("full", "mcp")
MCP_NAME = re.compile(r"mcp__(.+?)__(.+)", re.S)
ENCODINGS = {"hex": re.compile(r"[0-9a-f]{64}"),
             "sha256:hex": re.compile(r"sha256:[0-9a-f]{64}"),
             "base64url": re.compile(r"[A-Za-z0-9_-]{42}[AEIMQUYcgkosw048]")}
ESCAPES = {"\b": "\\b", "\t": "\\t", "\n": "\\n", "\f": "\\f", "\r": "\\r", '"': '\\"',
           "\\": "\\\\"}


class NoHash(ValueError):
    """A value that JCS cannot write exactly: the action has no hash."""


def jcs(value):
    out = []
    try:
        _write(value, out)
        return "".join(out).encode("utf-8")
    except RecursionError:
        raise NoHash("a value nested too deep") from None
    except UnicodeEncodeError:
        raise NoHash("a string with a lone surrogate") from None


def _write(v, out):
    if v is None:
        out.append("null")
    elif v is True:
        out.append("true")
    elif v is False:
        out.append("false")
    elif type(v) is int:
        if abs(v) > SAFE_INTEGER:
            raise NoHash(f"an integer outside the range of I-JSON: {v}")
        out.append(number(float(v)))
    elif type(v) is float:
        out.append(number(v))
    elif type(v) is str:
        out.append(string(v))
    elif type(v) is list:
        out.append("[")
        for i, x in enumerate(v):
            if i:
                out.append(",")
            _write(x, out)
        out.append("]")
    elif type(v) is dict:
        if not all(type(k) is str for k in v):
            raise NoHash("a key that is not a string")
        out.append("{")
        for i, k in enumerate(sorted(v, key=_utf16)):
            if i:
                out.append(",")
            out.append(string(k))
            out.append(":")
            _write(v[k], out)
        out.append("}")
    else:
        raise NoHash(f"not a JSON value: {type(v).__name__}")


def _utf16(key):
    """The key as its UTF-16 code units, for sorting (RFC 8785, section 3.2.3)."""
    return key.encode("utf-16-be")


def string(s):
    """A string as ECMAScript JSON.stringify writes it (RFC 8785, section 3.2.2.2).
    A lone surrogate is written too; jcs refuses it when it encodes the text."""
    out = ['"']
    for c in s:
        if c in ESCAPES:
            out.append(ESCAPES[c])
        elif c < " ":
            out.append("\\u%04x" % ord(c))
        else:
            out.append(c)
    out.append('"')
    return "".join(out)


def number(x):
    """An IEEE 754 double as ECMAScript Number::toString writes it (RFC 8785,
    section 3.2.2.3). Python's repr gives the shortest digits that read back as x,
    the nearest to x among them, as ECMAScript asks."""
    if not math.isfinite(x):
        raise NoHash(f"a number that is not finite: {x!r}")
    if x == 0:
        return "0"  # -0 too
    sign = "-" if x < 0 else ""
    r = repr(abs(x))
    mantissa, _, exp = r.partition("e")
    whole, _, frac = mantissa.partition(".")
    digits = whole + frac
    lead = len(digits) - len(digits.lstrip("0"))
    n = len(whole) + (int(exp) if exp else 0) - lead  # x = 0.DIGITS * 10**n
    digits = digits.strip("0")
    k = len(digits)
    if k <= n <= 21:
        return sign + digits + "0" * (n - k)
    if 0 < n <= 21:
        return sign + digits[:n] + "." + digits[n:]
    if -6 < n <= 0:
        return sign + "0." + "0" * -n + digits
    e = n - 1
    tail = ("e+" if e >= 0 else "e-") + str(abs(e))
    if k == 1:
        return sign + digits + tail
    return sign + digits[0] + "." + digits[1:] + tail


def options(x):
    if not (isinstance(x, dict) and {"over", "encoding"} <= set(x)
            <= {"over", "encoding", "prefix", "tool_name", "nfc"}):
        raise ValueError("host_options: action_hash names over, encoding and optionally "
                         "prefix, tool_name and nfc")
    if not all(isinstance(v, str) for k, v in x.items() if k != "tool_name"):
        raise ValueError("host_options: the values of action_hash are strings")
    if x["over"] not in OVER:
        raise ValueError("host_options: action_hash.over is input, tool_and_input or input_with_tool")
    if x["encoding"] not in ENCODINGS:
        raise ValueError("host_options: action_hash.encoding is hex, base64url or sha256:hex")
    if "tool_name" in x and (x["over"] == "input" or not _tool_names(x["tool_name"])):
        raise ValueError("host_options: action_hash.tool_name is full, mcp or an object of "
                         "names, and only with over tool_and_input or input_with_tool")
    if "nfc" in x and x["nfc"] != "require":
        raise ValueError("host_options: action_hash.nfc is require")
    if "prefix" in x:
        if not x["prefix"]:
            raise ValueError("host_options: action_hash.prefix is a string that is not empty")
        try:
            x["prefix"].encode("utf-8")
        except UnicodeEncodeError:
            raise ValueError("host_options: action_hash.prefix is not text") from None
    return x


def _tool_names(v):
    if isinstance(v, str):
        return v in TOOL_NAMES
    return (isinstance(v, dict) and len(v) > 0
            and all(isinstance(k, str) and isinstance(n, str) and n for k, n in v.items()))


def action_hash(tool, tool_input, opts):
    name = tool
    if isinstance(opts.get("tool_name"), dict):
        if tool not in opts["tool_name"]:
            raise NoHash(f"a tool that tool_name does not map: {tool!r}")
        name = opts["tool_name"][tool]
    elif opts.get("tool_name") == "mcp":
        m = MCP_NAME.fullmatch(tool) if isinstance(tool, str) else None
        if m is None:
            raise NoHash(f"a tool name not of the form mcp__SERVER__TOOL: {tool!r}")
        name = m.group(2)
    if opts["over"] == "input_with_tool":
        if type(tool_input) is not dict or "tool" in tool_input:
            raise NoHash("an input that is not an object, or has a key tool already")
        a = dict(tool_input, tool=name)
    else:
        a = tool_input if opts["over"] == "input" else {"tool": name, "input": tool_input}
    if opts.get("nfc") == "require":
        try:
            if _nfc(a) != a:  # never normalised: a string not in NFC has no digest
                raise NoHash("a string that is not in Unicode NFC")
        except RecursionError:
            raise NoHash("a value nested too deep") from None
    digest = hashlib.sha256(opts.get("prefix", "").encode("utf-8") + jcs(a)).digest()
    if opts["encoding"] == "hex":
        return digest.hex()
    if opts["encoding"] == "sha256:hex":
        return "sha256:" + digest.hex()
    return base64.urlsafe_b64encode(digest).decode("ascii").rstrip("=")


def _nfc(v):
    """v with every string, keys and values, in Unicode NFC."""
    if type(v) is str:
        return unicodedata.normalize("NFC", v)
    if type(v) is list:
        return [_nfc(x) for x in v]
    if type(v) is dict:
        return {_nfc(k): _nfc(x) for k, x in v.items()}
    return v


def of_the_form(value, opts):
    return isinstance(value, str) and ENCODINGS[opts["encoding"]].fullmatch(value) is not None
