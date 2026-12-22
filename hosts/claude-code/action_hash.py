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
      there is no digest: strings are never normalised. Before that, a string
      with one of the 50 combining marks whose class is not the same in the
      Unicode of every version of Python (unstable_mark, MARK_CLASSES and
      UNSTABLE_MARKS: those of the table of the translator, held here as
      constants) has no digest either, on every Python, and neither has, on a
      Python whose Unicode is newer than 15.0.0, a string with a combining mark
      that Unicode 15.0.0 does not have: whether it is in NFC would depend on
      the Python. hex is 64 lowercase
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
# The marks of the check of NFC ("nfc": "require"): the canonical combining class in
# Unicode 15.0.0 of every code point whose class is not 0, as ranges (first, last,
# class), and the 50 combining marks of Unicode 14.0.0 and 15.0.0 whose class Python
# 3.10 (Unicode 13.0.0) or 3.11 (14.0.0) does not know and gives as 0, as ranges (first,
# last). They are the lines class and unstable of the table of hidden characters of the
# translator (parser/hidden_characters.txt), written here because this file is
# installed alone beside a host module, where there is no table (README.md);
# tools/test_hidden_table.py checks that they are those of the table.
_CLASS_RANGES = (
    (0x0300, 0x0314, 230), (0x0315, 0x0315, 232), (0x0316, 0x0319, 220), (0x031A, 0x031A, 232),
    (0x031B, 0x031B, 216), (0x031C, 0x0320, 220), (0x0321, 0x0322, 202), (0x0323, 0x0326, 220),
    (0x0327, 0x0328, 202), (0x0329, 0x0333, 220), (0x0334, 0x0338, 1), (0x0339, 0x033C, 220), (0x033D, 0x0344, 230),
    (0x0345, 0x0345, 240), (0x0346, 0x0346, 230), (0x0347, 0x0349, 220), (0x034A, 0x034C, 230),
    (0x034D, 0x034E, 220), (0x0350, 0x0352, 230), (0x0353, 0x0356, 220), (0x0357, 0x0357, 230),
    (0x0358, 0x0358, 232), (0x0359, 0x035A, 220), (0x035B, 0x035B, 230), (0x035C, 0x035C, 233),
    (0x035D, 0x035E, 234), (0x035F, 0x035F, 233), (0x0360, 0x0361, 234), (0x0362, 0x0362, 233),
    (0x0363, 0x036F, 230), (0x0483, 0x0487, 230), (0x0591, 0x0591, 220), (0x0592, 0x0595, 230),
    (0x0596, 0x0596, 220), (0x0597, 0x0599, 230), (0x059A, 0x059A, 222), (0x059B, 0x059B, 220),
    (0x059C, 0x05A1, 230), (0x05A2, 0x05A7, 220), (0x05A8, 0x05A9, 230), (0x05AA, 0x05AA, 220),
    (0x05AB, 0x05AC, 230), (0x05AD, 0x05AD, 222), (0x05AE, 0x05AE, 228), (0x05AF, 0x05AF, 230),
    (0x05B0, 0x05B0, 10), (0x05B1, 0x05B1, 11), (0x05B2, 0x05B2, 12), (0x05B3, 0x05B3, 13), (0x05B4, 0x05B4, 14),
    (0x05B5, 0x05B5, 15), (0x05B6, 0x05B6, 16), (0x05B7, 0x05B7, 17), (0x05B8, 0x05B8, 18), (0x05B9, 0x05BA, 19),
    (0x05BB, 0x05BB, 20), (0x05BC, 0x05BC, 21), (0x05BD, 0x05BD, 22), (0x05BF, 0x05BF, 23), (0x05C1, 0x05C1, 24),
    (0x05C2, 0x05C2, 25), (0x05C4, 0x05C4, 230), (0x05C5, 0x05C5, 220), (0x05C7, 0x05C7, 18), (0x0610, 0x0617, 230),
    (0x0618, 0x0618, 30), (0x0619, 0x0619, 31), (0x061A, 0x061A, 32), (0x064B, 0x064B, 27), (0x064C, 0x064C, 28),
    (0x064D, 0x064D, 29), (0x064E, 0x064E, 30), (0x064F, 0x064F, 31), (0x0650, 0x0650, 32), (0x0651, 0x0651, 33),
    (0x0652, 0x0652, 34), (0x0653, 0x0654, 230), (0x0655, 0x0656, 220), (0x0657, 0x065B, 230),
    (0x065C, 0x065C, 220), (0x065D, 0x065E, 230), (0x065F, 0x065F, 220), (0x0670, 0x0670, 35),
    (0x06D6, 0x06DC, 230), (0x06DF, 0x06E2, 230), (0x06E3, 0x06E3, 220), (0x06E4, 0x06E4, 230),
    (0x06E7, 0x06E8, 230), (0x06EA, 0x06EA, 220), (0x06EB, 0x06EC, 230), (0x06ED, 0x06ED, 220),
    (0x0711, 0x0711, 36), (0x0730, 0x0730, 230), (0x0731, 0x0731, 220), (0x0732, 0x0733, 230),
    (0x0734, 0x0734, 220), (0x0735, 0x0736, 230), (0x0737, 0x0739, 220), (0x073A, 0x073A, 230),
    (0x073B, 0x073C, 220), (0x073D, 0x073D, 230), (0x073E, 0x073E, 220), (0x073F, 0x0741, 230),
    (0x0742, 0x0742, 220), (0x0743, 0x0743, 230), (0x0744, 0x0744, 220), (0x0745, 0x0745, 230),
    (0x0746, 0x0746, 220), (0x0747, 0x0747, 230), (0x0748, 0x0748, 220), (0x0749, 0x074A, 230),
    (0x07EB, 0x07F1, 230), (0x07F2, 0x07F2, 220), (0x07F3, 0x07F3, 230), (0x07FD, 0x07FD, 220),
    (0x0816, 0x0819, 230), (0x081B, 0x0823, 230), (0x0825, 0x0827, 230), (0x0829, 0x082D, 230),
    (0x0859, 0x085B, 220), (0x0898, 0x0898, 230), (0x0899, 0x089B, 220), (0x089C, 0x089F, 230),
    (0x08CA, 0x08CE, 230), (0x08CF, 0x08D3, 220), (0x08D4, 0x08E1, 230), (0x08E3, 0x08E3, 220),
    (0x08E4, 0x08E5, 230), (0x08E6, 0x08E6, 220), (0x08E7, 0x08E8, 230), (0x08E9, 0x08E9, 220),
    (0x08EA, 0x08EC, 230), (0x08ED, 0x08EF, 220), (0x08F0, 0x08F0, 27), (0x08F1, 0x08F1, 28), (0x08F2, 0x08F2, 29),
    (0x08F3, 0x08F5, 230), (0x08F6, 0x08F6, 220), (0x08F7, 0x08F8, 230), (0x08F9, 0x08FA, 220),
    (0x08FB, 0x08FF, 230), (0x093C, 0x093C, 7), (0x094D, 0x094D, 9), (0x0951, 0x0951, 230), (0x0952, 0x0952, 220),
    (0x0953, 0x0954, 230), (0x09BC, 0x09BC, 7), (0x09CD, 0x09CD, 9), (0x09FE, 0x09FE, 230), (0x0A3C, 0x0A3C, 7),
    (0x0A4D, 0x0A4D, 9), (0x0ABC, 0x0ABC, 7), (0x0ACD, 0x0ACD, 9), (0x0B3C, 0x0B3C, 7), (0x0B4D, 0x0B4D, 9),
    (0x0BCD, 0x0BCD, 9), (0x0C3C, 0x0C3C, 7), (0x0C4D, 0x0C4D, 9), (0x0C55, 0x0C55, 84), (0x0C56, 0x0C56, 91),
    (0x0CBC, 0x0CBC, 7), (0x0CCD, 0x0CCD, 9), (0x0D3B, 0x0D3C, 9), (0x0D4D, 0x0D4D, 9), (0x0DCA, 0x0DCA, 9),
    (0x0E38, 0x0E39, 103), (0x0E3A, 0x0E3A, 9), (0x0E48, 0x0E4B, 107), (0x0EB8, 0x0EB9, 118), (0x0EBA, 0x0EBA, 9),
    (0x0EC8, 0x0ECB, 122), (0x0F18, 0x0F19, 220), (0x0F35, 0x0F35, 220), (0x0F37, 0x0F37, 220),
    (0x0F39, 0x0F39, 216), (0x0F71, 0x0F71, 129), (0x0F72, 0x0F72, 130), (0x0F74, 0x0F74, 132),
    (0x0F7A, 0x0F7D, 130), (0x0F80, 0x0F80, 130), (0x0F82, 0x0F83, 230), (0x0F84, 0x0F84, 9), (0x0F86, 0x0F87, 230),
    (0x0FC6, 0x0FC6, 220), (0x1037, 0x1037, 7), (0x1039, 0x103A, 9), (0x108D, 0x108D, 220), (0x135D, 0x135F, 230),
    (0x1714, 0x1715, 9), (0x1734, 0x1734, 9), (0x17D2, 0x17D2, 9), (0x17DD, 0x17DD, 230), (0x18A9, 0x18A9, 228),
    (0x1939, 0x1939, 222), (0x193A, 0x193A, 230), (0x193B, 0x193B, 220), (0x1A17, 0x1A17, 230),
    (0x1A18, 0x1A18, 220), (0x1A60, 0x1A60, 9), (0x1A75, 0x1A7C, 230), (0x1A7F, 0x1A7F, 220), (0x1AB0, 0x1AB4, 230),
    (0x1AB5, 0x1ABA, 220), (0x1ABB, 0x1ABC, 230), (0x1ABD, 0x1ABD, 220), (0x1ABF, 0x1AC0, 220),
    (0x1AC1, 0x1AC2, 230), (0x1AC3, 0x1AC4, 220), (0x1AC5, 0x1AC9, 230), (0x1ACA, 0x1ACA, 220),
    (0x1ACB, 0x1ACE, 230), (0x1B34, 0x1B34, 7), (0x1B44, 0x1B44, 9), (0x1B6B, 0x1B6B, 230), (0x1B6C, 0x1B6C, 220),
    (0x1B6D, 0x1B73, 230), (0x1BAA, 0x1BAB, 9), (0x1BE6, 0x1BE6, 7), (0x1BF2, 0x1BF3, 9), (0x1C37, 0x1C37, 7),
    (0x1CD0, 0x1CD2, 230), (0x1CD4, 0x1CD4, 1), (0x1CD5, 0x1CD9, 220), (0x1CDA, 0x1CDB, 230), (0x1CDC, 0x1CDF, 220),
    (0x1CE0, 0x1CE0, 230), (0x1CE2, 0x1CE8, 1), (0x1CED, 0x1CED, 220), (0x1CF4, 0x1CF4, 230), (0x1CF8, 0x1CF9, 230),
    (0x1DC0, 0x1DC1, 230), (0x1DC2, 0x1DC2, 220), (0x1DC3, 0x1DC9, 230), (0x1DCA, 0x1DCA, 220),
    (0x1DCB, 0x1DCC, 230), (0x1DCD, 0x1DCD, 234), (0x1DCE, 0x1DCE, 214), (0x1DCF, 0x1DCF, 220),
    (0x1DD0, 0x1DD0, 202), (0x1DD1, 0x1DF5, 230), (0x1DF6, 0x1DF6, 232), (0x1DF7, 0x1DF8, 228),
    (0x1DF9, 0x1DF9, 220), (0x1DFA, 0x1DFA, 218), (0x1DFB, 0x1DFB, 230), (0x1DFC, 0x1DFC, 233),
    (0x1DFD, 0x1DFD, 220), (0x1DFE, 0x1DFE, 230), (0x1DFF, 0x1DFF, 220), (0x20D0, 0x20D1, 230), (0x20D2, 0x20D3, 1),
    (0x20D4, 0x20D7, 230), (0x20D8, 0x20DA, 1), (0x20DB, 0x20DC, 230), (0x20E1, 0x20E1, 230), (0x20E5, 0x20E6, 1),
    (0x20E7, 0x20E7, 230), (0x20E8, 0x20E8, 220), (0x20E9, 0x20E9, 230), (0x20EA, 0x20EB, 1), (0x20EC, 0x20EF, 220),
    (0x20F0, 0x20F0, 230), (0x2CEF, 0x2CF1, 230), (0x2D7F, 0x2D7F, 9), (0x2DE0, 0x2DFF, 230), (0x302A, 0x302A, 218),
    (0x302B, 0x302B, 228), (0x302C, 0x302C, 232), (0x302D, 0x302D, 222), (0x302E, 0x302F, 224), (0x3099, 0x309A, 8),
    (0xA66F, 0xA66F, 230), (0xA674, 0xA67D, 230), (0xA69E, 0xA69F, 230), (0xA6F0, 0xA6F1, 230), (0xA806, 0xA806, 9),
    (0xA82C, 0xA82C, 9), (0xA8C4, 0xA8C4, 9), (0xA8E0, 0xA8F1, 230), (0xA92B, 0xA92D, 220), (0xA953, 0xA953, 9),
    (0xA9B3, 0xA9B3, 7), (0xA9C0, 0xA9C0, 9), (0xAAB0, 0xAAB0, 230), (0xAAB2, 0xAAB3, 230), (0xAAB4, 0xAAB4, 220),
    (0xAAB7, 0xAAB8, 230), (0xAABE, 0xAABF, 230), (0xAAC1, 0xAAC1, 230), (0xAAF6, 0xAAF6, 9), (0xABED, 0xABED, 9),
    (0xFB1E, 0xFB1E, 26), (0xFE20, 0xFE26, 230), (0xFE27, 0xFE2D, 220), (0xFE2E, 0xFE2F, 230),
    (0x101FD, 0x101FD, 220), (0x102E0, 0x102E0, 220), (0x10376, 0x1037A, 230), (0x10A0D, 0x10A0D, 220),
    (0x10A0F, 0x10A0F, 230), (0x10A38, 0x10A38, 230), (0x10A39, 0x10A39, 1), (0x10A3A, 0x10A3A, 220),
    (0x10A3F, 0x10A3F, 9), (0x10AE5, 0x10AE5, 230), (0x10AE6, 0x10AE6, 220), (0x10D24, 0x10D27, 230),
    (0x10EAB, 0x10EAC, 230), (0x10EFD, 0x10EFF, 220), (0x10F46, 0x10F47, 220), (0x10F48, 0x10F4A, 230),
    (0x10F4B, 0x10F4B, 220), (0x10F4C, 0x10F4C, 230), (0x10F4D, 0x10F50, 220), (0x10F82, 0x10F82, 230),
    (0x10F83, 0x10F83, 220), (0x10F84, 0x10F84, 230), (0x10F85, 0x10F85, 220), (0x11046, 0x11046, 9),
    (0x11070, 0x11070, 9), (0x1107F, 0x1107F, 9), (0x110B9, 0x110B9, 9), (0x110BA, 0x110BA, 7),
    (0x11100, 0x11102, 230), (0x11133, 0x11134, 9), (0x11173, 0x11173, 7), (0x111C0, 0x111C0, 9),
    (0x111CA, 0x111CA, 7), (0x11235, 0x11235, 9), (0x11236, 0x11236, 7), (0x112E9, 0x112E9, 7),
    (0x112EA, 0x112EA, 9), (0x1133B, 0x1133C, 7), (0x1134D, 0x1134D, 9), (0x11366, 0x1136C, 230),
    (0x11370, 0x11374, 230), (0x11442, 0x11442, 9), (0x11446, 0x11446, 7), (0x1145E, 0x1145E, 230),
    (0x114C2, 0x114C2, 9), (0x114C3, 0x114C3, 7), (0x115BF, 0x115BF, 9), (0x115C0, 0x115C0, 7),
    (0x1163F, 0x1163F, 9), (0x116B6, 0x116B6, 9), (0x116B7, 0x116B7, 7), (0x1172B, 0x1172B, 9),
    (0x11839, 0x11839, 9), (0x1183A, 0x1183A, 7), (0x1193D, 0x1193E, 9), (0x11943, 0x11943, 7),
    (0x119E0, 0x119E0, 9), (0x11A34, 0x11A34, 9), (0x11A47, 0x11A47, 9), (0x11A99, 0x11A99, 9),
    (0x11C3F, 0x11C3F, 9), (0x11D42, 0x11D42, 7), (0x11D44, 0x11D45, 9), (0x11D97, 0x11D97, 9),
    (0x11F41, 0x11F42, 9), (0x16AF0, 0x16AF4, 1), (0x16B30, 0x16B36, 230), (0x16FF0, 0x16FF1, 6),
    (0x1BC9E, 0x1BC9E, 1), (0x1D165, 0x1D166, 216), (0x1D167, 0x1D169, 1), (0x1D16D, 0x1D16D, 226),
    (0x1D16E, 0x1D172, 216), (0x1D17B, 0x1D182, 220), (0x1D185, 0x1D189, 230), (0x1D18A, 0x1D18B, 220),
    (0x1D1AA, 0x1D1AD, 230), (0x1D242, 0x1D244, 230), (0x1E000, 0x1E006, 230), (0x1E008, 0x1E018, 230),
    (0x1E01B, 0x1E021, 230), (0x1E023, 0x1E024, 230), (0x1E026, 0x1E02A, 230), (0x1E08F, 0x1E08F, 230),
    (0x1E130, 0x1E136, 230), (0x1E2AE, 0x1E2AE, 230), (0x1E2EC, 0x1E2EF, 230), (0x1E4EC, 0x1E4ED, 232),
    (0x1E4EE, 0x1E4EE, 220), (0x1E4EF, 0x1E4EF, 230), (0x1E8D0, 0x1E8D6, 220), (0x1E944, 0x1E949, 230),
    (0x1E94A, 0x1E94A, 7),
)
_UNSTABLE_RANGES = (
    (0x0898, 0x089F), (0x08CA, 0x08D2), (0x0C3C, 0x0C3C), (0x1715, 0x1715), (0x1AC1, 0x1ACE), (0x1DFA, 0x1DFA),
    (0x10EFD, 0x10EFF), (0x10F82, 0x10F85), (0x11070, 0x11070), (0x11F41, 0x11F42), (0x1E08F, 0x1E08F),
    (0x1E2AE, 0x1E2AE), (0x1E4EC, 0x1E4EF),
)
MARK_CLASSES = {cp: k for first, last, k in _CLASS_RANGES for cp in range(first, last + 1)}
UNSTABLE_MARKS = frozenset(cp for first, last in _UNSTABLE_RANGES for cp in range(first, last + 1))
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
            mark = unstable_mark(a)
            if mark:  # before NFC: whether it is in NFC would depend on the Python
                raise NoHash(mark)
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


def unstable_mark(v):
    """The reason that there is no digest of v under "nfc": "require" when a
    string of v, a key or a value, has a combining mark of unstable class: the
    first character, in the order of v, that is in UNSTABLE_MARKS or whose
    canonical combining class in the Unicode of this Python
    (unicodedata.combining) is not its class in Unicode 15.0.0 (MARK_CLASSES, 0
    for a code point that it does not hold); None when no string has one."""
    if type(v) is str:
        for c in v:
            cp = ord(c)
            if cp in UNSTABLE_MARKS or unicodedata.combining(c) != MARK_CLASSES.get(cp, 0):
                return (f"a string with the combining mark U+{cp:04X}, whose class is not the same in the Unicode "
                        "of every version of Python: whether it is in NFC would depend on the Python")
        return None
    if type(v) is list:
        items = v
    elif type(v) is dict:
        items = [x for k, y in v.items() for x in (k, y)]
    else:
        return None
    for x in items:
        words = unstable_mark(x)
        if words:
            return words
    return None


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
