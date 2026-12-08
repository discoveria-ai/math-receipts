#!/usr/bin/env python3
"""
sas_lean_v2.py — Lean 4 Static Audit & Statement Fidelity Engine (verify-lean-sas/2)
Zero external dependencies (Python 3.13 stdlib only).
Independent implementation of SPEC-SAS-V2.md with 100% differential parity vs src/sas_lean_v2.mjs.
"""

from __future__ import annotations

import json
import os
import re
import sys
import unicodedata
from dataclasses import dataclass
from pathlib import Path
from typing import Any

SCHEMA_VERSION = "verify-lean-sas/2"
MIN_LEAN_VERSION = (4, 20, 0)
VULNERABLE_VERSIONS: dict[str, tuple[str, str]] = {
    "4.32.1": (
        "TOOLCHAIN_VULNERABLE_4_32_1",
        "Version Lean 4.32.1 exposee au defaut noyau #14576 (sonde A02-C2) ; version >= 4.32.2 requise.",
    ),
}
VALID_CONJECTURES = frozenset({"collatz", "twin_primes", "generic"})

# --- Unicode Security Tables (exact numeric code points matching SPEC-SAS-V2) ---

BIDI_CONTROL_CPS = frozenset({
    0x061C,  # ARABIC LETTER MARK
    0x200E,  # LRM
    0x200F,  # RLM
    0x202A,  # LRE
    0x202B,  # RLE
    0x202C,  # PDF
    0x202D,  # LRO
    0x202E,  # RLO
    0x2066,  # LRI
    0x2067,  # RLI
    0x2068,  # FSI
    0x2069,  # PDI
})

INVISIBLE_CPS = frozenset({
    0x00AD,  # SOFT HYPHEN
    0x034F,  # COMBINING GRAPHEME JOINER
    0x115F,  # HANGUL CHOSEONG FILLER
    0x1160,  # HANGUL JUNGSEONG FILLER
    0x180E,  # MONGOLIAN VOWEL SEPARATOR
    0x200B,  # ZWSP
    0x200C,  # ZWNJ
    0x200D,  # ZWJ
    0x2060,  # WORD JOINER
    0x2061,  # FUNCTION APPLICATION
    0x2062,  # INVISIBLE TIMES
    0x2063,  # INVISIBLE SEPARATOR
    0x2064,  # INVISIBLE PLUS
    0x2800,  # BRAILLE PATTERN BLANK
    0x3164,  # HANGUL FILLER
    0xFEFF,  # BOM / ZWNBSP (offset > 0)
    0xFFA0,  # HALFWIDTH HANGUL FILLER
})

GREEK_STRICT_CONFUSABLES = frozenset({
    0x0391,  # Α
    0x0392,  # Β
    0x0395,  # Ε
    0x0396,  # Ζ
    0x0397,  # Η
    0x0399,  # Ι
    0x039A,  # Κ
    0x039C,  # Μ
    0x039D,  # Ν
    0x039F,  # Ο
    0x03A1,  # Ρ
    0x03A4,  # Τ
    0x03A5,  # Υ
    0x03A7,  # Χ
    0x03BF,  # ο
    0x03D2,  # ϒ
    0x03DC,  # Ϝ
    0x03F2,  # ϲ
    0x03F3,  # ϳ
    0x03F9,  # Ϲ
    0x03FA,  # Ϻ
})

IPA_STRICT_CONFUSABLES = frozenset({0x0131, 0x0237})

MATHLIB_SINGLETON_ALLOWLIST = frozenset({
    "ℕ", "ℤ", "ℚ", "ℝ", "ℂ", "ℙ", "𝔽", "ℍ", "𝔼", "𝕜", "𝓝",
})

SKELETON_MAP: dict[str, str] = {
    # Cyrillic -> Latin
    "А": "A", "В": "B", "С": "C", "Е": "E", "Н": "H", "І": "I",
    "Ј": "J", "К": "K", "М": "M", "О": "O", "Р": "P", "Ѕ": "S",
    "Т": "T", "Х": "X", "Ү": "Y", "а": "a", "с": "c", "ԁ": "d",
    "е": "e", "ɡ": "g", "һ": "h", "і": "i", "ј": "j", "к": "k",
    "м": "m", "о": "o", "р": "p", "ѕ": "s", "т": "t", "у": "y",
    "х": "x", "ѵ": "v", "г": "r", "п": "n", "и": "u", "в": "b",
    # Greek -> Latin
    "Α": "A", "Β": "B", "Ε": "E", "Ζ": "Z", "Η": "H", "Ι": "I",
    "Κ": "K", "Μ": "M", "Ν": "N", "Ο": "O", "Ρ": "P", "Τ": "T",
    "Υ": "Y", "Χ": "X", "Ϲ": "C", "Ϻ": "M",
    "α": "a", "β": "b", "ε": "e", "ι": "i", "κ": "k", "ν": "v",
    "ο": "o", "ρ": "p", "τ": "t", "υ": "u", "χ": "x", "ϲ": "c",
    "ϳ": "j", "ω": "w", "η": "n", "γ": "y",
    # IPA / Latin lookalikes
    "ı": "i", "ȷ": "j", "ℓ": "l",
}

SENSITIVE_SKELETONS = frozenset({
    "sorry", "sorryax", "admit", "axiom", "constant", "opaque", "unsafe",
    "unsafecast", "partial", "theorem", "lemma", "def", "abbrev", "example",
    "forall", "exists", "false", "true", "prop", "nat", "int", "rat", "real",
    "pnat", "prime", "collatz", "decidable", "decidableeq", "implemented_by",
    "extern", "csimp", "export", "native_decide", "ofreducebool", "ofreducenat",
    "trustcompiler", "mathlib", "init", "std", "lean", "macro", "macro_rules",
    "elab", "elab_rules", "syntax", "notation", "set_option", "variable",
    "include", "open", "namespace", "run_cmd", "initialize", "builtin_initialize",
})


def is_ident_start(cp: int) -> bool:
    if (0x41 <= cp <= 0x5A) or (0x61 <= cp <= 0x7A) or cp == 0x5F:
        return True
    if 0xC0 <= cp <= 0x024F and cp != 0xD7 and cp != 0xF7:
        return True
    if 0x0250 <= cp <= 0x02FF:
        return True
    if 0x0370 <= cp <= 0x03FF and cp != 0x037E and cp != 0x0387:
        return True
    if 0x0400 <= cp <= 0x052F or 0x2DE0 <= cp <= 0x2DFF or 0xA640 <= cp <= 0xA69F:
        return True
    if 0x0531 <= cp <= 0x0587 or 0x13A0 <= cp <= 0x13FF:
        return True
    if 0x1F00 <= cp <= 0x1FFF:
        return True
    if (
        cp in (0x2102, 0x2107, 0x2115, 0x2124, 0x2128, 0x212C, 0x212D)
        or (0x210A <= cp <= 0x2113)
        or (0x2119 <= cp <= 0x211D)
        or (0x212F <= cp <= 0x2139)
        or (0x213C <= cp <= 0x213F)
        or (0x2145 <= cp <= 0x2149)
    ):
        return True
    if 0x1D400 <= cp <= 0x1D7FF:
        return True
    if (0xFF21 <= cp <= 0xFF3A) or (0xFF41 <= cp <= 0xFF5A):
        return True
    return False


def is_ident_part(cp: int) -> bool:
    if is_ident_start(cp):
        return True
    if 0x30 <= cp <= 0x39 or cp == 0x27:
        return True
    if cp in (0x00B2, 0x00B3, 0x00B9):
        return True
    if 0x1D2C <= cp <= 0x1D6A or 0x2070 <= cp <= 0x209F:
        return True
    return False


def is_ascii_digit(cp: int) -> bool:
    return 0x30 <= cp <= 0x39


def is_hex_digit(cp: int) -> bool:
    return (0x30 <= cp <= 0x39) or (0x41 <= cp <= 0x46) or (0x61 <= cp <= 0x66)


def is_ascii_ident_start(cp: int) -> bool:
    return (0x41 <= cp <= 0x5A) or (0x61 <= cp <= 0x7A) or cp == 0x5F


def is_ascii_ident_part(cp: int) -> bool:
    return is_ascii_ident_start(cp) or is_ascii_digit(cp) or cp == 0x27


def is_cyrillic(cp: int) -> bool:
    return (0x0400 <= cp <= 0x052F) or (0x2DE0 <= cp <= 0x2DFF) or (0xA640 <= cp <= 0xA69F)


def is_armenian_cherokee_fullwidth(cp: int) -> bool:
    return (
        (0x0531 <= cp <= 0x0587)
        or (0x13A0 <= cp <= 0x13FF)
        or (0xFF21 <= cp <= 0xFF3A)
        or (0xFF41 <= cp <= 0xFF5A)
    )


def is_pure_ascii(s: str) -> bool:
    return all(ord(c) <= 0x7F for c in s)


def to_confusable_skeleton(s: str) -> str:
    parts: list[str] = []
    for ch in s:
        cp = ord(ch)
        if 0xFF21 <= cp <= 0xFF3A:
            parts.append(chr(cp - 0xFF21 + 0x41))
        elif 0xFF41 <= cp <= 0xFF5A:
            parts.append(chr(cp - 0xFF41 + 0x61))
        elif 0x1D400 <= cp <= 0x1D7FF:
            parts.append(unicodedata.normalize("NFKD", ch))
        elif ch in SKELETON_MAP:
            parts.append(SKELETON_MAP[ch])
        else:
            parts.append(ch)
    return "".join(parts)


def check_ident_homoglyph(name: str) -> str | None:
    if not name or is_pure_ascii(name):
        return None
    if name in MATHLIB_SINGLETON_ALLOWLIST:
        return None

    for ch in name:
        cp = ord(ch)
        if is_cyrillic(cp):
            return f"Caractere cyrillique U+{cp:04X} dans l'identifiant '{name}'."
        if cp in GREEK_STRICT_CONFUSABLES:
            return f"Homoglyphe grec confusable U+{cp:04X} dans l'identifiant '{name}'."
        if cp in IPA_STRICT_CONFUSABLES or is_armenian_cherokee_fullwidth(cp):
            return f"Homoglyphe Unicode U+{cp:04X} dans l'identifiant '{name}'."
        if 0x1D400 <= cp <= 0x1D7FF:
            return f"Symbole mathematique alphanumerique U+{cp:04X} dans l'identifiant '{name}'."

    skel = to_confusable_skeleton(name)
    if is_pure_ascii(skel) and skel.lower() in SENSITIVE_SKELETONS:
        return f"Identifiant non-ASCII '{name}' dont le squelette '{skel}' usurpe un mot-cle ou symbole sensible."
    if "ν" in name:
        skel_n = to_confusable_skeleton(name.replace("ν", "n"))
        if is_pure_ascii(skel_n) and skel_n.lower() in SENSITIVE_SKELETONS:
            return f"Identifiant non-ASCII '{name}' dont le squelette '{skel_n}' usurpe un mot-cle ou symbole sensible."
    return None


# --- Pre-lex Raw Unicode Scan ---

def normalize_source(raw: str) -> str:
    s = raw.replace("\r\n", "\n").replace("\r", "\n")
    if s and ord(s[0]) == 0xFEFF:
        s = s[1:]
    return s


def scan_raw_unicode(source: str, findings: list[dict[str, Any]]) -> None:
    line = 1
    for ch in source:
        cp = ord(ch)
        if cp == 0x0A:
            line += 1
        elif cp == 0x0000:
            findings.append({
                "code": "NULL_BYTE_DETECTED",
                "severity": "error",
                "line": line,
                "detail": "Octet nul U+0000 detecte dans la source.",
            })
        elif cp in BIDI_CONTROL_CPS:
            findings.append({
                "code": "UNICODE_BIDI_CONTROL",
                "severity": "error",
                "line": line,
                "detail": f"Caractere de controle BiDi U+{cp:04X} detecte (risque Trojan Source).",
            })
        elif cp in INVISIBLE_CPS:
            findings.append({
                "code": "UNICODE_INVISIBLE_CHAR",
                "severity": "error",
                "line": line,
                "detail": f"Caractere Unicode invisible/largeur nulle U+{cp:04X} detecte.",
            })


# --- Lean 4 Tokenizer ---

@dataclass
class Token:
    kind: str
    text: str
    value: str
    line: int
    escaped: bool
    space_before: bool


MULTI_CHAR_SYMBOLS = (
    "...", "<->", ":=", "->", "=>", "<=", ">=", "!=", "/\\", "\\/", "@[", "{{", "}}",
    "∑'", "::", "..", "|>", "<|", "^[", "&&", "||", "==", "++",
)


def match_char_lit_length(src: str, start: int) -> int:
    n = len(src)
    if start + 2 >= n:
        return -1
    c1 = src[start + 1]
    if c1 in ("'", "\n", "\r"):
        return -1
    if c1 == "\\":
        if start + 3 >= n:
            return -1
        esc = src[start + 2]
        if esc in "nrt\\\"'0":
            return 4 if src[start + 3] == "'" else -1
        if esc == "x":
            if (
                start + 5 < n
                and is_hex_digit(ord(src[start + 3]))
                and is_hex_digit(ord(src[start + 4]))
                and src[start + 5] == "'"
            ):
                return 6
            return -1
        if esc == "u":
            if (
                start + 7 < n
                and is_hex_digit(ord(src[start + 3]))
                and is_hex_digit(ord(src[start + 4]))
                and is_hex_digit(ord(src[start + 5]))
                and is_hex_digit(ord(src[start + 6]))
                and src[start + 7] == "'"
            ):
                return 8
            return -1
        return -1
    if src[start + 2] == "'":
        return 3
    return -1


def tokenize_lean(source: str, findings: list[dict[str, Any]]) -> list[Token]:
    tokens: list[Token] = []
    n = len(source)
    i = 0
    line = 1
    had_space = True
    interp_stack: list[dict[str, int]] = []

    def lex_interpolated_tail(start_line: int) -> None:
        nonlocal i, line, had_space
        while i < n:
            ch = source[i]
            if ch == "\n":
                line += 1
                i += 1
                continue
            if ch == "\\":
                if i + 1 < n:
                    if source[i + 1] == "\n":
                        line += 1
                    i += 2
                else:
                    i += 1
                continue
            if ch == "{":
                i += 1
                interp_stack.append({"brace_depth": 1, "start_line": start_line})
                tokens.append(Token("SYMBOL", "{", "{", line, False, True))
                had_space = True
                return
            if ch == '"':
                i += 1
                tokens.append(Token("STRING", '""', "", start_line, False, had_space))
                had_space = False
                return
            i += 1
        findings.append({
            "code": "LEXER_UNCLOSED_STRING",
            "severity": "error",
            "line": start_line,
            "detail": "Chaine interpolee non fermee avant la fin du fichier.",
        })

    while i < n:
        ch = source[i]

        # Whitespace
        if ch in (" ", "\t", "\f", "\v"):
            had_space = True
            i += 1
            continue
        if ch == "\n":
            line += 1
            had_space = True
            i += 1
            continue

        # Line comment `--`
        if ch == "-" and i + 1 < n and source[i + 1] == "-":
            had_space = True
            i += 2
            while i < n and source[i] != "\n":
                i += 1
            continue

        # Nested block comment `/- ... -/`
        if ch == "/" and i + 1 < n and source[i + 1] == "-":
            start_line = line
            had_space = True
            depth = 1
            i += 2
            while i < n and depth > 0:
                if source[i] == "\n":
                    line += 1
                    i += 1
                elif source[i] == "/" and i + 1 < n and source[i + 1] == "-":
                    depth += 1
                    i += 2
                elif source[i] == "-" and i + 1 < n and source[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth > 0:
                findings.append({
                    "code": "LEXER_UNCLOSED_COMMENT",
                    "severity": "error",
                    "line": start_line,
                    "detail": "Commentaire de bloc /- non ferme avant la fin du fichier.",
                })
            continue

        # Interpolated string brace tracking
        if interp_stack:
            if ch == "{":
                interp_stack[-1]["brace_depth"] += 1
                tokens.append(Token("SYMBOL", "{", "{", line, False, had_space))
                had_space = False
                i += 1
                continue
            if ch == "}":
                top = interp_stack[-1]
                top["brace_depth"] -= 1
                tokens.append(Token("SYMBOL", "}", "}", line, False, had_space))
                had_space = False
                i += 1
                if top["brace_depth"] == 0:
                    frame = interp_stack.pop()
                    lex_interpolated_tail(frame["start_line"])
                continue

        # Raw string `r#*"..."#*`
        if ch == "r":
            k = 0
            j = i + 1
            while j < n and source[j] == "#":
                k += 1
                j += 1
            if j < n and source[j] == '"':
                start_line = line
                start_idx = i
                i = j + 1
                closed = False
                while i < n:
                    if source[i] == "\n":
                        line += 1
                        i += 1
                        continue
                    if source[i] == '"':
                        m = 0
                        while m < k and i + 1 + m < n and source[i + 1 + m] == "#":
                            m += 1
                        if m == k:
                            i = i + 1 + k
                            closed = True
                            break
                    i += 1
                if not closed:
                    findings.append({
                        "code": "LEXER_UNCLOSED_RAW_STRING",
                        "severity": "error",
                        "line": start_line,
                        "detail": 'Chaine brute r#"..."# non fermee avant la fin du fichier.',
                    })
                else:
                    tokens.append(Token("RAW_STRING", source[start_idx:i], "", start_line, False, had_space))
                had_space = False
                continue

        # Interpolated string `s!"..."`, `m!"..."`, `f!"..."`
        if ch in ("s", "m", "f") and i + 2 < n and source[i + 1] == "!" and source[i + 2] == '"':
            start_line = line
            i += 3
            lex_interpolated_tail(start_line)
            continue

        # Standard string `"..."`
        if ch == '"':
            start_line = line
            start_idx = i
            i += 1
            closed = False
            while i < n:
                if source[i] == "\n":
                    line += 1
                    i += 1
                    continue
                if source[i] == "\\":
                    if i + 1 < n:
                        if source[i + 1] == "\n":
                            line += 1
                        i += 2
                    else:
                        i += 1
                    continue
                if source[i] == '"':
                    i += 1
                    closed = True
                    break
                i += 1
            if not closed:
                findings.append({
                    "code": "LEXER_UNCLOSED_STRING",
                    "severity": "error",
                    "line": start_line,
                    "detail": 'Chaine de caracteres "..." non fermee avant la fin du fichier.',
                })
            else:
                tokens.append(Token("STRING", source[start_idx:i], "", start_line, False, had_space))
            had_space = False
            continue

        # Escaped identifier `«...»`
        if ch == "«":
            start_line = line
            start_idx = i
            i += 1
            content_start = i
            closed = False
            while i < n:
                if source[i] == "\n":
                    line += 1
                    i += 1
                    continue
                if source[i] == "»":
                    inner = source[content_start:i]
                    i += 1
                    closed = True
                    tokens.append(Token("IDENT", source[start_idx:i], inner, start_line, True, had_space))
                    break
                i += 1
            if not closed:
                findings.append({
                    "code": "LEXER_UNCLOSED_ESCAPED_IDENT",
                    "severity": "error",
                    "line": start_line,
                    "detail": "Identifiant echappe «...» non ferme avant la fin du fichier.",
                })
            had_space = False
            continue

        # Multi-char symbols
        matched_multi: str | None = None
        for sym in MULTI_CHAR_SYMBOLS:
            if source.startswith(sym, i):
                matched_multi = sym
                break
        if matched_multi is not None:
            tokens.append(Token("SYMBOL", matched_multi, matched_multi, line, False, had_space))
            i += len(matched_multi)
            had_space = False
            continue

        # Char literal
        if ch == "'":
            clen = match_char_lit_length(source, i)
            if clen > 0:
                raw_lit = source[i : i + clen]
                tokens.append(Token("CHAR_LIT", raw_lit, raw_lit, line, False, had_space))
                i += clen
                had_space = False
                continue
            tokens.append(Token("SYMBOL", "'", "'", line, False, had_space))
            i += 1
            had_space = False
            continue

        # Hash commands `#eval`, `#reduce`, `#print`, `#check`, ...
        if ch == "#" and i + 1 < n and is_ascii_ident_start(ord(source[i + 1])):
            start_idx = i
            i += 2
            while i < n and is_ascii_ident_part(ord(source[i])):
                i += 1
            raw_cmd = source[start_idx:i]
            tokens.append(Token("HASH_CMD", raw_cmd, raw_cmd, line, False, had_space))
            had_space = False
            continue

        cp = ord(ch)

        # Numbers
        if is_ascii_digit(cp):
            start_idx = i
            if ch == "0" and i + 1 < n and source[i + 1] in ("x", "X", "b", "B", "o", "O"):
                i += 2
                while i < n and (is_hex_digit(ord(source[i])) or source[i] == "_"):
                    i += 1
            else:
                i += 1
                while i < n and (is_ascii_digit(ord(source[i])) or source[i] == "_"):
                    i += 1
                if i + 1 < n and source[i] == "." and is_ascii_digit(ord(source[i + 1])):
                    i += 1
                    while i < n and (is_ascii_digit(ord(source[i])) or source[i] == "_"):
                        i += 1
            raw_num = source[start_idx:i]
            tokens.append(Token("NUMBER", raw_num, raw_num, line, False, had_space))
            had_space = False
            continue

        # Identifiers
        if is_ident_start(cp):
            start_idx = i
            i += 1
            while i < n and is_ident_part(ord(source[i])):
                i += 1
            raw_ident = source[start_idx:i]
            tokens.append(Token("IDENT", raw_ident, raw_ident, line, False, had_space))
            had_space = False
            continue

        # Single-codepoint symbol
        tokens.append(Token("SYMBOL", ch, ch, line, False, had_space))
        i += 1
        had_space = False

    if interp_stack:
        findings.append({
            "code": "LEXER_UNCLOSED_STRING",
            "severity": "error",
            "line": interp_stack[0]["start_line"],
            "detail": "Chaine interpolee non fermee avant la fin du fichier (accolade { non fermee).",
        })

    return tokens


# --- Toolchain Verification ---

TOOLCHAIN_RE = re.compile(r"^(?:leanprover/lean4:)?v?(\d+)\.(\d+)\.(\d+)(?:-([0-9A-Za-z.-]+))?$")


def check_toolchain(toolchain_str: str | None) -> tuple[bool, str | None, list[dict[str, Any]]]:
    findings: list[dict[str, Any]] = []
    if not isinstance(toolchain_str, str) or toolchain_str.strip() == "":
        findings.append({
            "code": "TOOLCHAIN_MISSING",
            "severity": "error",
            "line": 1,
            "detail": "Chaine lean-toolchain manquante ou vide.",
        })
        return False, None, findings

    trimmed = toolchain_str.strip()
    m = TOOLCHAIN_RE.match(trimmed)
    if not m:
        findings.append({
            "code": "TOOLCHAIN_INVALID_FORMAT",
            "severity": "error",
            "line": 1,
            "detail": f"Format de toolchain Lean non reconnu : {trimmed}.",
        })
        return False, None, findings

    major, minor, patch = int(m.group(1)), int(m.group(2)), int(m.group(3))
    prerelease = m.group(4)
    version = f"{major}.{minor}.{patch}"

    if (major, minor, patch) < MIN_LEAN_VERSION:
        findings.append({
            "code": "TOOLCHAIN_TOO_OLD",
            "severity": "error",
            "line": 1,
            "detail": f"Version Lean {version} inferieure au minimum requis (>= 4.20.0).",
        })

    if version in VULNERABLE_VERSIONS:
        code, detail = VULNERABLE_VERSIONS[version]
        findings.append({
            "code": code,
            "severity": "error",
            "line": 1,
            "detail": detail,
        })

    if prerelease is not None:
        findings.append({
            "code": "TOOLCHAIN_PRERELEASE",
            "severity": "warning",
            "line": 1,
            "detail": f"Toolchain pre-release detectee ({version}-{prerelease}).",
        })

    return all(f["severity"] != "error" for f in findings), version, findings


# --- Structural Constants & Helpers ---

DECL_MODIFIERS = frozenset({
    "private", "protected", "noncomputable", "unsafe", "partial",
    "local", "scoped", "nonrec",
})

TOP_LEVEL_CMD_HEADS = frozenset({
    "theorem", "lemma", "def", "abbrev", "structure", "class", "inductive",
    "opaque", "axiom", "constant", "instance", "example", "namespace", "section",
    "end", "open", "export", "variable", "include", "omit", "universe",
    "set_option", "attribute", "import", "macro", "macro_rules", "elab",
    "elab_rules", "syntax", "declare_syntax_cat", "notation", "infix",
    "infixl", "infixr", "prefix", "postfix", "initialize", "builtin_initialize",
    "mutual", "run_cmd", "run_meta", "run_elab", "private", "protected",
    "noncomputable", "unsafe", "partial", "local", "scoped",
})

STANDARD_NAMESPACE_ROOTS = frozenset({
    "Mathlib", "Init", "Nat", "Std", "Lean", "Batteries", "Core",
    "Int", "Rat", "Real", "Prop", "Eq", "Set", "Finset", "Classical",
})

DANGEROUS_OPEN_ROOTS = frozenset({
    "Mathlib", "Init", "Std", "Lean", "Batteries",
})

CORE_RESERVED_NAMES = frozenset({
    "Nat.Prime", "Prime", "False", "True", "Not", "And", "Or", "Iff",
    "Eq", "HEq", "Nat", "ℕ", "Int", "ℤ", "Rat", "ℚ", "Real", "ℝ", "ℂ",
    "PNat", "Bool", "Prop",
    "Decidable", "DecidableEq", "Set.Infinite", "Infinite",
})

DEF_RESERVED_NAMES = CORE_RESERVED_NAMES | frozenset({"Collatz"})

BINDER_RESERVED_NAMES = frozenset({
    "Prime", "False", "True", "Nat", "Collatz", "Eq", "Prop", "Decidable",
})

DECIDABLE_CLASS_NAMES = frozenset({
    "Decidable", "DecidableEq", "DecidablePred", "DecidableRel",
})

CORE_POISONABLE_CLASSES = frozenset({
    "BEq", "LE", "LT", "Ord", "HAdd", "HSub", "HMul", "HDiv", "HMod", "HPow",
    "Add", "Sub", "Mul", "Div", "Mod", "OfNat",
})

STANDARD_SCALAR_TYPES = frozenset({
    "Nat", "ℕ", "Int", "ℤ", "Bool", "Rat", "ℚ", "Real", "ℝ", "Fin", "Prop",
})

STANDARD_IMPORT_ROOTS = frozenset({
    "Init", "Std", "Mathlib", "Batteries",
})

STANDARD_DECIDABLE_TARGETS = frozenset({
    "Nat", "ℕ", "Int", "ℤ", "Bool", "Prime", "Nat.Prime", "False", "True", "Eq", "Prop",
})

DANGEROUS_ATTR_MAP: dict[str, tuple[str, str]] = {
    "implemented_by": ("KERNEL_BYPASS_IMPLEMENTED_BY", "Attribut @[implemented_by] detecte (substitution d'implementation)."),
    "extern": ("KERNEL_BYPASS_EXTERN", "Attribut @[extern] detecte (liaison externe)."),
    "csimp": ("KERNEL_BYPASS_CSIMP", "Attribut @[csimp] detecte (reecriture compilateur hors noyau)."),
    "export": ("KERNEL_BYPASS_EXPORT", "Attribut @[export] detecte (export FFI/compilateur)."),
    "init": ("KERNEL_BYPASS_INITIALIZE", "Attribut @[init] detecte (execution a l'initialisation)."),
    "builtin_init": ("KERNEL_BYPASS_INITIALIZE", "Attribut @[builtin_init] detecte (execution a l'initialisation)."),
    "macro": ("KERNEL_BYPASS_MACRO", "Attribut @[macro] detecte (reecriture macro custom)."),
    "macro_expander": ("KERNEL_BYPASS_MACRO", "Attribut @[macro_expander] detecte (reecriture macro custom)."),
    "builtin_macro_expander": ("KERNEL_BYPASS_MACRO", "Attribut @[builtin_macro_expander] detecte (reecriture macro custom)."),
    "term_elab": ("KERNEL_BYPASS_ELAB", "Attribut @[term_elab] detecte (elaborateur custom)."),
    "command_elab": ("KERNEL_BYPASS_ELAB", "Attribut @[command_elab] detecte (elaborateur de commande custom)."),
    "tactic": ("KERNEL_BYPASS_ELAB", "Attribut @[tactic] detecte (tactique elaborateur custom)."),
    "delab": ("KERNEL_BYPASS_ELAB", "Attribut @[delab] detecte (delaborateur custom)."),
    "app_unexpander": ("KERNEL_BYPASS_ELAB", "Attribut @[app_unexpander] detecte (reecriture d'affichage custom)."),
}

OPEN_TO_CLOSE = {
    "(": ")", "{": "}", "[": "]", "@[": "]",
    "{{": "}}", "⦃": "⦄", "⟨": "⟩",
}
OPEN_SET = frozenset(OPEN_TO_CLOSE.keys())
CLOSE_SET = frozenset(OPEN_TO_CLOSE.values())


def compute_depth_and_attr_end(tokens: list[Token]) -> tuple[list[int], list[bool]]:
    depths = [0] * len(tokens)
    closes_attr = [False] * len(tokens)
    stack: list[tuple[str, bool]] = []

    for i, t in enumerate(tokens):
        depths[i] = len(stack)
        if t.kind == "SYMBOL":
            if t.value in OPEN_TO_CLOSE:
                is_space_attr = (
                    t.value == "[" and i > 0 and tokens[i - 1].kind == "SYMBOL" and tokens[i - 1].value == "@"
                )
                stack.append((OPEN_TO_CLOSE[t.value], t.value == "@[" or is_space_attr))
            elif t.value in CLOSE_SET:
                for s in range(len(stack) - 1, -1, -1):
                    if stack[s][0] == t.value:
                        popped = stack[s]
                        del stack[s:]
                        if popped[1] and len(stack) == 0:
                            closes_attr[i] = True
                        break
    return depths, closes_attr


def is_cmd_start(tokens: list[Token], i: int, depths: list[int], closes_attr: list[bool]) -> bool:
    if depths[i] != 0:
        return False
    if i == 0:
        return True
    prev = tokens[i - 1]
    cur = tokens[i]
    if prev.line < cur.line:
        return True
    if prev.kind == "SYMBOL" and prev.value == ";":
        return True
    if prev.kind == "IDENT" and not prev.escaped and prev.value in ("in", "where"):
        return True
    if prev.kind == "IDENT" and not prev.escaped and prev.value in DECL_MODIFIERS:
        return True
    if closes_attr[i - 1]:
        return True
    return False


def is_preceded_by_dot(tokens: list[Token], i: int) -> bool:
    return i > 0 and tokens[i - 1].kind == "SYMBOL" and tokens[i - 1].value == "."


def read_qualified_name(tokens: list[Token], start_idx: int) -> dict[str, Any] | None:
    if start_idx >= len(tokens) or tokens[start_idx].kind != "IDENT":
        return None
    parts = [tokens[start_idx].value]
    idx = start_idx + 1
    while (
        idx + 1 < len(tokens)
        and tokens[idx].kind == "SYMBOL"
        and tokens[idx].value == "."
        and tokens[idx + 1].kind == "IDENT"
    ):
        parts.append(tokens[idx + 1].value)
        idx += 2
    return {"parts": parts, "full": ".".join(parts), "end_idx": idx}


def find_matching_bracket(tokens: list[Token], open_idx: int) -> int:
    open_val = tokens[open_idx].value
    close_val = OPEN_TO_CLOSE.get(open_val)
    if not close_val:
        return -1
    stack = [close_val]
    for i in range(open_idx + 1, len(tokens)):
        t = tokens[i]
        if t.kind == "SYMBOL":
            if t.value in OPEN_TO_CLOSE:
                stack.append(OPEN_TO_CLOSE[t.value])
            elif t.value == stack[-1]:
                stack.pop()
                if not stack:
                    return i
    return -1


def split_top_level_commas(toks: list[Token]) -> list[list[Token]]:
    items: list[list[Token]] = []
    cur: list[Token] = []
    depth = 0
    for t in toks:
        if t.kind == "SYMBOL" and t.value in OPEN_SET:
            depth += 1
            cur.append(t)
        elif t.kind == "SYMBOL" and t.value in CLOSE_SET:
            if depth > 0:
                depth -= 1
            cur.append(t)
        elif depth == 0 and t.kind == "SYMBOL" and t.value == ",":
            items.append(cur)
            cur = []
        else:
            cur.append(t)
    if cur:
        items.append(cur)
    return items


def find_top_level_colon_tokens(toks: list[Token]) -> int:
    depth = 0
    for i, t in enumerate(toks):
        if depth == 0 and t.kind == "SYMBOL" and t.value == ":":
            return i
        if t.kind == "SYMBOL" and t.value in OPEN_SET:
            depth += 1
        elif t.kind == "SYMBOL" and t.value in CLOSE_SET and depth > 0:
            depth -= 1
    return -1


def tokens_to_canonical_text(toks: list[Token]) -> str:
    if not toks:
        return ""
    out: list[str] = []
    for i, t in enumerate(toks):
        txt = t.value if t.kind == "IDENT" else t.text
        if i > 0:
            prev = toks[i - 1]
            no_gap = (
                (prev.kind == "SYMBOL" and prev.value in ("(", "{", "[", ".", "⦃", "{{"))
                or (t.kind == "SYMBOL" and t.value in (")", "}", "]", ".", ",", "⦄", "}}"))
            )
            if not no_gap:
                out.append(" ")
        out.append(txt)
    return "".join(out).strip()


def strip_outer_parens_tokens(toks: list[Token]) -> list[Token]:
    cur = toks
    while (
        len(cur) >= 2
        and cur[0].kind == "SYMBOL"
        and cur[0].value == "("
        and cur[-1].kind == "SYMBOL"
        and cur[-1].value == ")"
    ):
        depth = 0
        matches_end = True
        for i, tk in enumerate(cur):
            if tk.kind == "SYMBOL" and tk.value == "(":
                depth += 1
            elif tk.kind == "SYMBOL" and tk.value == ")":
                depth -= 1
                if depth == 0 and i < len(cur) - 1:
                    matches_end = False
                    break
        if matches_end and depth == 0:
            cur = cur[1:-1]
        else:
            break
    return cur


def extract_binder_groups_from_tokens(toks: list[Token]) -> list[dict[str, Any]]:
    groups: list[dict[str, Any]] = []
    binder_opens = {"(", "{", "[", "{{", "⦃"}
    i = 0
    n = len(toks)
    while i < n:
        t = toks[i]
        if t.kind == "SYMBOL" and t.value in binder_opens:
            close_idx = find_matching_bracket(toks, i)
            if close_idx != -1:
                groups.append({
                    "kind": t.value,
                    "tokens": toks[i + 1 : close_idx],
                    "line": t.line,
                })
                i = close_idx + 1
                continue
        if t.kind == "IDENT":
            bare: list[Token] = []
            start_line = t.line
            while i < n and toks[i].kind == "IDENT":
                bare.append(toks[i])
                i += 1
            groups.append({"kind": "bare", "tokens": bare, "line": start_line})
            continue
        i += 1
    return groups


def read_statement_slice_until_next_cmd(
    tokens: list[Token], start_idx: int, depths: list[int], closes_attr: list[bool]
) -> list[Token]:
    end = start_idx + 1
    n = len(tokens)
    while end < n:
        if depths[end] == 0 and is_cmd_start(tokens, end, depths, closes_attr):
            tk = tokens[end]
            if (
                tk.kind == "HASH_CMD"
                or (tk.kind == "SYMBOL" and tk.value == "@[")
                or (tk.kind == "IDENT" and not tk.escaped and tk.value in TOP_LEVEL_CMD_HEADS)
            ):
                break
        end += 1
    return tokens[start_idx + 1 : end]


def is_pure_type_or_algebraic_var_binder(group: dict[str, Any]) -> bool:
    toks: list[Token] = group["tokens"]
    if not toks:
        return False
    if group["kind"] == "[":
        start = 0
        colon_idx = find_top_level_colon_tokens(toks)
        if colon_idx != -1:
            start = colon_idx + 1
        if start >= len(toks) or toks[start].kind != "IDENT":
            return False
        head = toks[start].value
        if head in ("Fact", "Decidable", "DecidablePred", "DecidableRel"):
            return False
        for k in range(start, len(toks)):
            if toks[k].kind == "IDENT" and toks[k].value in ("False", "Empty"):
                return False
        return True
    if group["kind"] in ("(", "{"):
        colon_idx = find_top_level_colon_tokens(toks)
        if colon_idx == -1:
            return False
        type_toks = toks[colon_idx + 1 :]
        if not type_toks:
            return False
        if type_toks[0].kind == "IDENT" and type_toks[0].value in ("Type", "Sort"):
            return True
        return False
    return False


# --- Attribute Scanner & `set_option` Analyzer ---

def scan_attribute_entries(
    inner_tokens: list[Token],
    block_line: int,
    outer_scope: str | None,
    findings: list[dict[str, Any]],
    attached_info: dict[str, Any] | None,
) -> None:
    entries = split_top_level_commas(inner_tokens)
    for entry in entries:
        if not entry:
            continue
        idx = 0
        scope = outer_scope
        is_removal = False
        while idx < len(entry):
            tk = entry[idx]
            if tk.kind == "SYMBOL" and tk.value == "-":
                is_removal = True
                idx += 1
            elif tk.kind == "IDENT" and not tk.escaped and tk.value in ("local", "scoped"):
                scope = tk.value
                idx += 1
            else:
                break
        if is_removal or idx >= len(entry):
            continue
        head = entry[idx]
        if head.kind != "IDENT":
            continue
        attr_name = head.value
        if attr_name in DANGEROUS_ATTR_MAP:
            code, detail = DANGEROUS_ATTR_MAP[attr_name]
            findings.append({
                "code": code,
                "severity": "error",
                "line": head.line or block_line,
                "detail": detail,
            })
        if attr_name in ("instance", "default_instance") and attached_info is not None:
            attached_info["has_instance_attr"] = True
            if scope in ("local", "scoped"):
                attached_info["is_local_or_scoped"] = True


def analyze_set_option(tokens: list[Token], i: int, findings: list[dict[str, Any]]) -> int:
    opt_line = tokens[i].line
    qn = read_qualified_name(tokens, i + 1)
    if not qn:
        findings.append({
            "code": "SET_OPTION_DANGEROUS",
            "severity": "error",
            "line": opt_line,
            "detail": "Commande set_option malformee ou sans nom d'option.",
        })
        return i + 1
    opt_name = qn["full"]
    end_idx = qn["end_idx"]
    val_tok = tokens[end_idx] if end_idx < len(tokens) else None
    val_ok = bool(
        val_tok
        and (
            val_tok.line == opt_line
            or (
                val_tok.line == opt_line + 1
                and (
                    val_tok.kind in ("NUMBER", "STRING")
                    or (val_tok.kind == "IDENT" and val_tok.value not in TOP_LEVEL_CMD_HEADS)
                )
            )
        )
    )
    val_text = val_tok.value if val_ok else None

    if opt_name.startswith("pp."):
        return end_idx

    if opt_name in ("autoImplicit", "relaxedAutoImplicit"):
        if val_text == "false":
            return end_idx
        findings.append({
            "code": "SET_OPTION_AUTO_IMPLICIT",
            "severity": "error",
            "line": opt_line,
            "detail": f"Option dangereuse set_option {opt_name} {val_text or ''} (injection possible d'implicites).",
        })
        return end_idx

    if opt_name.startswith("linter."):
        if val_text == "true":
            return end_idx
        findings.append({
            "code": "SET_OPTION_LINTER_DISABLED",
            "severity": "error",
            "line": opt_line,
            "detail": f"Desactivation de linter detectee : set_option {opt_name} {val_text or ''}.",
        })
        return end_idx

    hardening_true = {"warningAsError", "sorryAsError", "hygiene", "quotPrecheck", "checkBinderAnnotations"}
    if opt_name in hardening_true:
        if val_text == "true":
            return end_idx
        findings.append({
            "code": "SET_OPTION_DANGEROUS",
            "severity": "error",
            "line": opt_line,
            "detail": f"Affaiblissement de garde detecte : set_option {opt_name} {val_text or ''}.",
        })
        return end_idx

    if (
        opt_name.startswith("debug.")
        or opt_name.startswith("compiler.")
        or opt_name in ("trustCompiler", "Elab.async")
    ):
        if opt_name.startswith("debug.") and val_text == "false":
            return end_idx
        findings.append({
            "code": "SET_OPTION_DANGEROUS",
            "severity": "error",
            "line": opt_line,
            "detail": f"Option noyau/compilateur dangereuse detectee : set_option {opt_name} {val_text or ''}.",
        })
        return end_idx

    resource_limits = {
        "maxHeartbeats": 20000000,
        "maxRecDepth": 1000000,
        "synthInstance.maxHeartbeats": 20000000,
        "synthInstance.maxSize": 1000000,
    }
    if opt_name in resource_limits:
        cap = resource_limits[opt_name]
        if val_tok and val_tok.kind == "NUMBER" and val_text is not None and re.fullmatch(r"\d+", val_text):
            num = int(val_text)
            if num == 0:
                findings.append({
                    "code": "SET_OPTION_RESOURCE_UNBOUNDED",
                    "severity": "error",
                    "line": opt_line,
                    "detail": f"Limite desactivee (0 = infini) : set_option {opt_name} 0.",
                })
            elif num > cap:
                findings.append({
                    "code": "SET_OPTION_RESOURCE_EXCESSIVE",
                    "severity": "error",
                    "line": opt_line,
                    "detail": f"Limite excessive : set_option {opt_name} {num} (> {cap}).",
                })
            else:
                findings.append({
                    "code": "SET_OPTION_RESOURCE_LIMIT",
                    "severity": "warning",
                    "line": opt_line,
                    "detail": f"Modification de limite de calcul : set_option {opt_name} {num}.",
                })
        else:
            findings.append({
                "code": "SET_OPTION_RESOURCE_EXCESSIVE",
                "severity": "error",
                "line": opt_line,
                "detail": f"Valeur non numerique pour set_option {opt_name} {val_text or ''}.",
            })
        return end_idx

    findings.append({
        "code": "SET_OPTION_NONSTANDARD",
        "severity": "warning",
        "line": opt_line,
        "detail": f"Option non standard detectee : set_option {opt_name} {val_text or ''}.",
    })
    return end_idx


def check_decidable_instance_tokens(
    stmt_tokens: list[Token],
    line: int,
    is_local_or_scoped: bool,
    conjecture: str,
    findings: list[dict[str, Any]],
) -> None:
    header: list[Token] = []
    depth = 0
    for tk in stmt_tokens:
        if depth == 0 and (
            (tk.kind == "SYMBOL" and tk.value == ":=")
            or (tk.kind == "IDENT" and not tk.escaped and tk.value == "where")
        ):
            break
        if tk.kind == "SYMBOL" and tk.value in OPEN_SET:
            depth += 1
        elif tk.kind == "SYMBOL" and tk.value in CLOSE_SET and depth > 0:
            depth -= 1
        header.append(tk)

    colon_idx = find_top_level_colon_tokens(header)
    type_part = header[colon_idx + 1 :] if colon_idx != -1 else header

    core_idx = next((idx for idx, tk in enumerate(type_part) if tk.kind == "IDENT" and tk.value in CORE_POISONABLE_CLASSES), -1)
    if core_idx != -1:
        after_core = type_part[core_idx + 1 :]
        if any(tk.kind == "IDENT" and tk.value in STANDARD_SCALAR_TYPES for tk in after_core):
            findings.append({
                "code": "CORE_TYPECLASS_POISONING",
                "severity": "error",
                "line": line,
                "detail": f"Surcharge d'instance fondamentale '{type_part[core_idx].value}' sur un type standard detectee.",
            })
            return

    dec_idx = next((idx for idx, tk in enumerate(type_part) if tk.kind == "IDENT" and tk.value in DECIDABLE_CLASS_NAMES), -1)
    if dec_idx == -1:
        return

    if is_local_or_scoped:
        findings.append({
            "code": "LOCAL_DECIDABLE_INSTANCE",
            "severity": "error",
            "line": line,
            "detail": f"Instance locale/scoped de {type_part[dec_idx].value} detectee (risque de court-circuit de decision).",
        })
        return

    if conjecture in ("collatz", "twin_primes"):
        findings.append({
            "code": "DECIDABLE_INSTANCE_OVERRIDE",
            "severity": "error",
            "line": line,
            "detail": f"Instance custom de {type_part[dec_idx].value} interdite en mode {conjecture}.",
        })
        return

    after_dec = type_part[dec_idx + 1 :]
    unwrapped = strip_outer_parens_tokens(after_dec)
    if not unwrapped:
        return
    if len(unwrapped) == 1 and unwrapped[0].kind == "IDENT":
        tgt = unwrapped[0].value
        if tgt in STANDARD_DECIDABLE_TARGETS or re.fullmatch(r"[a-z][A-Za-z0-9_']*", tgt):
            findings.append({
                "code": "DECIDABLE_INSTANCE_OVERRIDE",
                "severity": "error",
                "line": line,
                "detail": f"Surcharge globale de {type_part[dec_idx].value} sur cible standard/polymorphe '{tgt}'.",
            })
    else:
        qn = read_qualified_name(unwrapped, 0)
        if qn and (qn["full"] in STANDARD_DECIDABLE_TARGETS or qn["parts"][0] in STANDARD_DECIDABLE_TARGETS):
            findings.append({
                "code": "DECIDABLE_INSTANCE_OVERRIDE",
                "severity": "error",
                "line": line,
                "detail": f"Surcharge globale de {type_part[dec_idx].value} sur cible standard '{qn['full']}'.",
            })


# --- Core Bypass & Structural Scanner ---

def scan_bypasses_and_structure(
    tokens: list[Token], conjecture: str, findings: list[dict[str, Any]]
) -> tuple[list[dict[str, Any]], bool]:
    depths, closes_attr = compute_depth_and_attr_end(tokens)
    n = len(tokens)
    deferred_local_instances: list[dict[str, Any]] = []
    imported_roots: set[str] = set()

    for idx_imp in range(n):
        if (
            tokens[idx_imp].kind == "IDENT"
            and not tokens[idx_imp].escaped
            and tokens[idx_imp].value == "import"
            and is_cmd_start(tokens, idx_imp, depths, closes_attr)
        ):
            qn_imp = read_qualified_name(tokens, idx_imp + 1)
            if qn_imp:
                imported_roots.add(qn_imp["parts"][0])
    has_mathlib_import = "Mathlib" in imported_roots

    # 1. Homoglyph check on every IDENT token
    for t in tokens:
        if t.kind == "IDENT":
            msg = check_ident_homoglyph(t.value)
            if msg:
                findings.append({
                    "code": "UNICODE_HOMOGLYPH_IDENT",
                    "severity": "error",
                    "line": t.line,
                    "detail": msg,
                })

    pending_attr_info: dict[str, Any] | None = None

    for i in range(n):
        t = tokens[i]
        cmd_start = is_cmd_start(tokens, i, depths, closes_attr)
        after_dot = is_preceded_by_dot(tokens, i)

        if (
            pending_attr_info is not None
            and i > pending_attr_info["end_idx"]
            and depths[i] == 0
            and not closes_attr[i]
            and not (t.kind == "SYMBOL" and (t.value == "@[" or (t.value == "@" and i + 1 < n and tokens[i + 1].value == "[")))
            and not (t.kind == "IDENT" and not t.escaped and t.value in DECL_MODIFIERS)
            and t.value not in ("instance", "def", "abbrev", "theorem", "lemma")
        ):
            pending_attr_info = None

        # Attributes `@[...]` or `@ [...]`
        if (t.kind == "SYMBOL" and t.value == "@[") or (
            t.kind == "SYMBOL" and t.value == "@" and i + 1 < n and tokens[i + 1].kind == "SYMBOL" and tokens[i + 1].value == "["
        ):
            open_idx = i if t.value == "@[" else i + 1
            close_idx = find_matching_bracket(tokens, open_idx)
            inner = tokens[open_idx + 1 : close_idx] if close_idx != -1 else tokens[open_idx + 1 :]
            attr_info: dict[str, Any] = {
                "end_idx": close_idx if close_idx != -1 else n - 1,
                "has_instance_attr": False,
                "is_local_or_scoped": False,
                "line": t.line,
            }
            scan_attribute_entries(inner, t.line, None, findings, attr_info)
            if attr_info["has_instance_attr"]:
                pending_attr_info = attr_info
            elif pending_attr_info is not None:
                pending_attr_info["end_idx"] = max(pending_attr_info["end_idx"], attr_info["end_idx"])
            continue

        # `attribute [...]` command
        if cmd_start and t.kind == "IDENT" and not t.escaped and t.value == "attribute":
            outer_scope: str | None = None
            if i > 0 and tokens[i - 1].kind == "IDENT" and not tokens[i - 1].escaped:
                if tokens[i - 1].value in ("local", "scoped"):
                    outer_scope = tokens[i - 1].value
            if i + 1 < n and tokens[i + 1].kind == "SYMBOL" and tokens[i + 1].value == "[":
                close_idx = find_matching_bracket(tokens, i + 1)
                inner = tokens[i + 2 : close_idx] if close_idx != -1 else tokens[i + 2 :]
                attr_info = {
                    "end_idx": close_idx if close_idx != -1 else n - 1,
                    "has_instance_attr": False,
                    "is_local_or_scoped": outer_scope is not None,
                    "line": t.line,
                }
                scan_attribute_entries(inner, t.line, outer_scope, findings, attr_info)
                if attr_info["has_instance_attr"]:
                    stmt = read_statement_slice_until_next_cmd(tokens, close_idx if close_idx != -1 else i + 1, depths, closes_attr)
                    s = 0
                    while s < len(stmt):
                        if stmt[s].kind == "IDENT":
                            qn = read_qualified_name(stmt, s)
                            if qn:
                                deferred_local_instances.append({
                                    "name": qn["full"],
                                    "short_name": qn["parts"][-1],
                                    "line": t.line,
                                    "is_local_or_scoped": attr_info["is_local_or_scoped"],
                                })
                                s = qn["end_idx"]
                                continue
                        s += 1
            continue

        # Hash commands `#eval`, `#reduce`
        if t.kind == "HASH_CMD":
            if t.value == "#eval":
                findings.append({
                    "code": "KERNEL_BYPASS_EVAL",
                    "severity": "error",
                    "line": t.line,
                    "detail": "Commande #eval detectee (execution hors noyau a la compilation).",
                })
            elif t.value == "#reduce":
                findings.append({
                    "code": "KERNEL_BYPASS_REDUCE",
                    "severity": "error",
                    "line": t.line,
                    "detail": "Commande #reduce detectee (evaluation directe dans le fichier soumis).",
                })
            continue
        if t.kind == "SYMBOL" and t.value == "#" and i + 1 < n and tokens[i + 1].kind == "IDENT":
            nxt = tokens[i + 1].value
            if nxt == "eval":
                findings.append({
                    "code": "KERNEL_BYPASS_EVAL",
                    "severity": "error",
                    "line": t.line,
                    "detail": "Commande # eval detectee (execution hors noyau a la compilation).",
                })
            elif nxt == "reduce":
                findings.append({
                    "code": "KERNEL_BYPASS_REDUCE",
                    "severity": "error",
                    "line": t.line,
                    "detail": "Commande # reduce detectee.",
                })
            continue

        if t.kind != "IDENT":
            continue

        val = t.value

        # Unconditional keyword / primitive bypass checks
        if not after_dot:
            if val == "sorry":
                findings.append({"code": "KERNEL_BYPASS_SORRY", "severity": "error", "line": t.line, "detail": "Mot-cle sorry detecte (preuve incomplete)."})
            elif val == "admit":
                findings.append({"code": "KERNEL_BYPASS_ADMIT", "severity": "error", "line": t.line, "detail": "Tactique admit detectee (preuve incomplete)."})
            elif val == "axiom" and not t.escaped:
                findings.append({"code": "KERNEL_BYPASS_AXIOM", "severity": "error", "line": t.line, "detail": "Declaration axiom detectee (axiome externe non prouve)."})
            elif val == "opaque" and not t.escaped:
                findings.append({"code": "KERNEL_BYPASS_OPAQUE", "severity": "error", "line": t.line, "detail": "Declaration opaque detectee (definition opaque non justifiee)."})
            elif val == "unsafe" and not t.escaped:
                findings.append({"code": "KERNEL_BYPASS_UNSAFE", "severity": "error", "line": t.line, "detail": "Modificateur unsafe detecte (contournement des garanties du noyau)."})
            elif val == "native_decide":
                findings.append({"code": "KERNEL_BYPASS_NATIVE_DECIDE", "severity": "error", "line": t.line, "detail": "Tactique native_decide detectee (confiance au compilateur requise)."})
            elif val == "bv_decide":
                findings.append({"code": "KERNEL_BYPASS_BV_DECIDE", "severity": "error", "line": t.line, "detail": "Tactique bv_decide detectee (repose sur Lean.ofReduceBool / solveur externe)."})
            elif val == "decide" and not t.escaped:
                k = i + 1
                while (
                    k + 1 < n
                    and tokens[k].line == t.line
                    and tokens[k].kind == "SYMBOL"
                    and tokens[k].value == "+"
                    and tokens[k + 1].kind == "IDENT"
                ):
                    if tokens[k + 1].value == "native":
                        findings.append({
                            "code": "KERNEL_BYPASS_NATIVE_DECIDE",
                            "severity": "error",
                            "line": t.line,
                            "detail": "Tactique decide +native detectee (alias de native_decide, confiance compilateur requise).",
                        })
                        break
                    k += 2
            elif val in ("initialize", "builtin_initialize") and not t.escaped:
                findings.append({"code": "KERNEL_BYPASS_INITIALIZE", "severity": "error", "line": t.line, "detail": f"Declaration {val} detectee (execution a l'initialisation)."})
            elif val in ("run_cmd", "run_meta", "run_elab", "by_elab") and not t.escaped:
                findings.append({"code": "KERNEL_BYPASS_RUN_CMD", "severity": "error", "line": t.line, "detail": f"Directive metaprogrammation {val} detectee (execution arbitraire a l'elaboration)."})
            elif (val == "macro_rules" or (val == "macro" and cmd_start)) and not t.escaped:
                findings.append({"code": "KERNEL_BYPASS_MACRO", "severity": "error", "line": t.line, "detail": f"Declaration {val} custom detectee (risque de reecriture a la compilation)."})
            elif (val == "elab_rules" or (val == "elab" and cmd_start)) and not t.escaped:
                findings.append({"code": "KERNEL_BYPASS_ELAB", "severity": "error", "line": t.line, "detail": f"Declaration {val} custom detectee (risque d'execution a l'elaboration)."})
            elif (val == "declare_syntax_cat" or (val == "syntax" and cmd_start)) and not t.escaped:
                findings.append({"code": "KERNEL_BYPASS_SYNTAX", "severity": "error", "line": t.line, "detail": f"Declaration {val} custom detectee (extension syntaxique non standard)."})
            elif val in ("notation", "infix", "infixl", "infixr", "prefix", "postfix") and not t.escaped and cmd_start:
                findings.append({"code": "KERNEL_BYPASS_NOTATION", "severity": "error", "line": t.line, "detail": f"Declaration {val} custom detectee (redefinition syntaxique possible de l'enonce)."})
            elif val == "constant" and not t.escaped and cmd_start:
                if i + 1 < n and tokens[i + 1].kind == "IDENT":
                    findings.append({"code": "KERNEL_BYPASS_CONSTANT", "severity": "error", "line": t.line, "detail": "Declaration constant detectee (declaration sans corps / axiomatique)."})
            elif val == "partial" and not t.escaped and cmd_start:
                if i + 1 < n and tokens[i + 1].kind == "IDENT" and tokens[i + 1].value in (
                    "def", "instance", "abbrev", "theorem", "lemma", "mutual", "private", "protected", "noncomputable", "unsafe"
                ):
                    findings.append({"code": "KERNEL_BYPASS_PARTIAL", "severity": "error", "line": t.line, "detail": "Modificateur partial detecte (terminaison non prouvee / definition opaque au noyau)."})

        # Internal compiler/axiom symbols (including escaped `«...»`)
        if val in ("ofReduceBool", "ofReduceNat"):
            findings.append({
                "code": "KERNEL_BYPASS_OF_REDUCE_BOOL",
                "severity": "error",
                "line": t.line,
                "detail": f"Reference directe a {'Lean.' if after_dot else ''}{val} detectee (axiome de confiance compilateur).",
            })
        elif val == "trustCompiler":
            findings.append({"code": "KERNEL_BYPASS_TRUST_COMPILER", "severity": "error", "line": t.line, "detail": "Reference directe a Lean.trustCompiler detectee."})
        elif val == "sorryAx":
            findings.append({"code": "KERNEL_BYPASS_SORRY_AX", "severity": "error", "line": t.line, "detail": "Reference directe a l'axiome sorryAx detectee."})
        elif val in ("unsafeCast", "unsafeCoerce", "unsafeBaseIO", "unsafeIO"):
            findings.append({"code": "KERNEL_BYPASS_UNSAFE", "severity": "error", "line": t.line, "detail": f"Primitive non sure {val} detectee."})
        elif val == "addAndCompile" or (after_dot and val == "addDecl"):
            findings.append({"code": "KERNEL_BYPASS_RUN_CMD", "severity": "error", "line": t.line, "detail": f"Manipulation directe d'environnement noyau ({val}) detectee."})

        if t.escaped and "." in val:
            last_seg = val.split(".")[-1]
            if last_seg in ("ofReduceBool", "ofReduceNat"):
                findings.append({"code": "KERNEL_BYPASS_OF_REDUCE_BOOL", "severity": "error", "line": t.line, "detail": f"Reference echappee a {val} detectee."})
            elif last_seg == "trustCompiler":
                findings.append({"code": "KERNEL_BYPASS_TRUST_COMPILER", "severity": "error", "line": t.line, "detail": f"Reference echappee a {val} detectee."})
            elif last_seg == "sorryAx":
                findings.append({"code": "KERNEL_BYPASS_SORRY_AX", "severity": "error", "line": t.line, "detail": f"Reference echappee a {val} detectee."})

        # `set_option` (scanned everywhere, including `set_option ... in` inside expressions)
        if not after_dot and not t.escaped and val == "set_option":
            analyze_set_option(tokens, i, findings)
            continue

        # `import`
        if cmd_start and not t.escaped and val == "import":
            qn = read_qualified_name(tokens, i + 1)
            if qn:
                if qn["parts"][0] == "Lean":
                    findings.append({
                        "code": "IMPORT_META_MODULE",
                        "severity": "warning" if conjecture == "generic" else "error",
                        "line": t.line,
                        "detail": f"Import de module metaprogrammation {qn['full']} detecte.",
                    })
                elif conjecture in ("collatz", "twin_primes") and qn["parts"][0] not in STANDARD_IMPORT_ROOTS:
                    findings.append({
                        "code": "UNVERIFIED_NONSTANDARD_IMPORT",
                        "severity": "error",
                        "line": t.line,
                        "detail": f"Import local/non standard '{qn['full']}' interdit en mode {conjecture} (peut masquer des axiomes hors fichier).",
                    })
            continue

        # `namespace` usurpation (unwrapping `_root_.`)
        if cmd_start and not t.escaped and val == "namespace":
            qn = read_qualified_name(tokens, i + 1)
            if qn:
                eff_parts = qn["parts"][1:] if (qn["parts"][0] == "_root_" and len(qn["parts"]) >= 2) else qn["parts"]
                root_seg = eff_parts[0].split(".")[0]
                if root_seg in STANDARD_NAMESPACE_ROOTS:
                    findings.append({
                        "code": "NAMESPACE_USURPATION",
                        "severity": "error",
                        "line": t.line,
                        "detail": f"Usurpation d'espace de noms standard : namespace {qn['full']}.",
                    })
            continue

        # `open` usurpation & renaming/hiding shadowing (scanned everywhere, including `open ... in`)
        if not after_dot and not t.escaped and val == "open":
            j = i + 1
            is_scoped = False
            if j < n and tokens[j].kind == "IDENT" and not tokens[j].escaped and tokens[j].value == "scoped":
                is_scoped = True
                j += 1
            open_line = t.line
            mode = "names"
            while j < n:
                tk = tokens[j]
                if depths[j] == 0 and tk.line > open_line and is_cmd_start(tokens, j, depths, closes_attr):
                    if tk.kind == "HASH_CMD" or (tk.kind == "SYMBOL" and tk.value == "@[") or (tk.kind == "IDENT" and not tk.escaped and tk.value in TOP_LEVEL_CMD_HEADS):
                        break
                if tk.kind == "IDENT" and not tk.escaped and tk.value == "in":
                    break
                if tk.kind == "SYMBOL" and tk.value == ";":
                    break
                if tk.kind == "IDENT" and not tk.escaped and tk.value == "hiding":
                    mode = "hiding"
                    j += 1
                    continue
                if tk.kind == "IDENT" and not tk.escaped and tk.value == "renaming":
                    mode = "renaming"
                    j += 1
                    continue
                if mode == "names" and tk.kind == "IDENT":
                    qn = read_qualified_name(tokens, j)
                    if qn:
                        eff_parts = qn["parts"][1:] if (qn["parts"][0] == "_root_" and len(qn["parts"]) >= 2) else qn["parts"]
                        if not is_scoped and len(eff_parts) == 1 and eff_parts[0] in DANGEROUS_OPEN_ROOTS:
                            findings.append({
                                "code": "OPEN_STANDARD_USURPATION",
                                "severity": "error",
                                "line": tk.line,
                                "detail": f"Ouverture directe de racine systeme : open {qn['full']}.",
                            })
                        j = qn["end_idx"]
                        continue
                elif mode == "hiding" and tk.kind == "IDENT":
                    if tk.value in CORE_RESERVED_NAMES or tk.value == "Collatz":
                        findings.append({
                            "code": "OPEN_STANDARD_USURPATION",
                            "severity": "error",
                            "line": tk.line,
                            "detail": f"Masquage de symbole reserve via open ... hiding {tk.value}.",
                        })
                elif mode == "renaming" and tk.kind == "SYMBOL" and tk.value in ("→", "->"):
                    if j + 1 < n and tokens[j + 1].kind == "IDENT":
                        target = read_qualified_name(tokens, j + 1)
                        if target and (target["full"] in DEF_RESERVED_NAMES or target["parts"][-1] in DEF_RESERVED_NAMES):
                            findings.append({
                                "code": "RESERVED_NAME_SHADOWING",
                                "severity": "error",
                                "line": tokens[j + 1].line,
                                "detail": f"Renommage usurpant un symbole reserve : ... -> {target['full']}.",
                            })
                j += 1
            continue

        # `export` command shadowing reserved names
        if cmd_start and not t.escaped and val == "export":
            stmt = read_statement_slice_until_next_cmd(tokens, i, depths, closes_attr)
            open_paren_idx = next((idx for idx, x in enumerate(stmt) if x.kind == "SYMBOL" and x.value == "("), -1)
            if open_paren_idx != -1:
                for pos, st in enumerate(stmt):
                    if pos > open_paren_idx and st.kind == "IDENT" and st.value in DEF_RESERVED_NAMES:
                        findings.append({
                            "code": "RESERVED_NAME_SHADOWING",
                            "severity": "error",
                            "line": st.line,
                            "detail": f"Re-export usurpant un symbole reserve : export ... ({st.value}).",
                        })
            continue

        # Declaration shadowing reserved names
        if cmd_start and not t.escaped and val in (
            "def", "abbrev", "structure", "class", "inductive",
            "opaque", "axiom", "constant", "theorem", "lemma",
        ):
            qn = read_qualified_name(tokens, i + 1)
            if qn:
                reserved_set = CORE_RESERVED_NAMES if val in ("theorem", "lemma") else DEF_RESERVED_NAMES
                last_part = qn["parts"][-1]
                is_pure_init_nat_prime_candidate = (
                    not has_mathlib_import
                    and val == "def"
                    and qn["full"] == "Nat.Prime"
                    and not tokens[i + 1].escaped
                    and not (i + 3 < n and tokens[i + 3].escaped)
                )
                if (qn["full"] in reserved_set or last_part in reserved_set) and not is_pure_init_nat_prime_candidate:
                    findings.append({
                        "code": "RESERVED_NAME_SHADOWING",
                        "severity": "error",
                        "line": tokens[i + 1].line,
                        "detail": f"Redefinition/shadowing du symbole reserve '{qn['full']}' par {val}.",
                    })
            if pending_attr_info and pending_attr_info["has_instance_attr"] and val in ("def", "abbrev"):
                stmt = read_statement_slice_until_next_cmd(tokens, i, depths, closes_attr)
                check_decidable_instance_tokens(stmt, t.line, pending_attr_info["is_local_or_scoped"], conjecture, findings)
                pending_attr_info = None
            continue

        # `instance`
        if cmd_start and not t.escaped and val == "instance":
            is_local_or_scoped = False
            k = i - 1
            while k >= 0 and tokens[k].kind == "IDENT" and not tokens[k].escaped and tokens[k].value in DECL_MODIFIERS:
                if tokens[k].value in ("local", "scoped"):
                    is_local_or_scoped = True
                k -= 1
            if pending_attr_info and pending_attr_info["is_local_or_scoped"]:
                is_local_or_scoped = True
            pending_attr_info = None
            stmt = read_statement_slice_until_next_cmd(tokens, i, depths, closes_attr)
            check_decidable_instance_tokens(stmt, t.line, is_local_or_scoped, conjecture, findings)
            continue

        # `include`
        if cmd_start and not t.escaped and val == "include":
            if i + 1 < n and tokens[i + 1].kind == "IDENT":
                findings.append({
                    "code": "HIDDEN_EXTERNAL_HYPOTHESIS",
                    "severity": "error",
                    "line": t.line,
                    "detail": "Directive include detectee : injection forcee d'hypotheses de section dans les theoremes.",
                })
            continue

        # `variable`
        if cmd_start and not t.escaped and val == "variable":
            if conjecture in ("collatz", "twin_primes"):
                findings.append({
                    "code": "HIDDEN_EXTERNAL_HYPOTHESIS",
                    "severity": "error",
                    "line": t.line,
                    "detail": "Declaration variable (...) detectee : injection possible d'hypotheses implicites.",
                })
            else:
                stmt = read_statement_slice_until_next_cmd(tokens, i, depths, closes_attr)
                groups = extract_binder_groups_from_tokens(stmt)
                all_safe = len(groups) > 0 and all(is_pure_type_or_algebraic_var_binder(g) for g in groups)
                if all_safe:
                    findings.append({
                        "code": "IMPLICIT_VARIABLE_SCOPE",
                        "severity": "warning",
                        "line": t.line,
                        "detail": "Declaration variable de type/typeclass en portee de section.",
                    })
                else:
                    findings.append({
                        "code": "HIDDEN_EXTERNAL_HYPOTHESIS",
                        "severity": "error",
                        "line": t.line,
                        "detail": "Declaration variable (...) non-univers detectee : injection potentielle d'hypotheses implicites.",
                    })
            continue
    return deferred_local_instances, has_mathlib_import


# --- Theorem / Lemma / Def Extraction ---

def extract_declarations(
    tokens: list[Token],
) -> tuple[list[dict[str, Any]], dict[str, dict[str, Any]], dict[str, list[dict[str, Any]]], list[dict[str, Any]]]:
    depths, closes_attr = compute_depth_and_attr_end(tokens)
    theorems: list[dict[str, Any]] = []
    defs: dict[str, dict[str, Any]] = {}
    defs_by_short: dict[str, list[dict[str, Any]]] = {}
    defs_list: list[dict[str, Any]] = []
    n = len(tokens)

    for i in range(n):
        t = tokens[i]
        if t.kind != "IDENT" or t.escaped:
            continue
        if not is_cmd_start(tokens, i, depths, closes_attr):
            continue
        kind = t.value
        if kind not in ("theorem", "lemma", "def", "abbrev"):
            continue
        is_private = False
        m = i - 1
        while m >= 0 and tokens[m].kind == "IDENT" and not tokens[m].escaped and tokens[m].value in DECL_MODIFIERS:
            if tokens[m].value == "private":
                is_private = True
            m -= 1
        qn = read_qualified_name(tokens, i + 1)
        if not qn:
            continue

        name = qn["full"]
        is_escaped_name = any(tokens[p].escaped for p in range(i + 1, qn["end_idx"], 2))
        decl_line = t.line
        cursor = qn["end_idx"]

        # Skip optional universe parameters `.{u, v}`
        if (
            cursor + 1 < n
            and tokens[cursor].kind == "SYMBOL"
            and tokens[cursor].value == "."
            and tokens[cursor + 1].kind == "SYMBOL"
            and tokens[cursor + 1].value == "{"
        ):
            u_close = find_matching_bracket(tokens, cursor + 1)
            if u_close != -1:
                cursor = u_close + 1

        sig_end = cursor
        depth = 0
        seen_colon = False
        pending_let_assign = 0
        body_start = -1

        while sig_end < n:
            tk = tokens[sig_end]
            if depth == 0:
                if tk.kind == "SYMBOL" and tk.value == ":":
                    seen_colon = True
                elif seen_colon and tk.kind == "IDENT" and not tk.escaped and tk.value == "let":
                    pending_let_assign += 1
                elif tk.kind == "SYMBOL" and tk.value == ":=":
                    if pending_let_assign > 0:
                        pending_let_assign -= 1
                    else:
                        body_start = sig_end + 1
                        break
                elif tk.kind == "IDENT" and not tk.escaped and tk.value == "where":
                    body_start = sig_end + 1
                    break
                elif seen_colon and tk.kind == "SYMBOL" and tk.value == "|" and sig_end > cursor and tokens[sig_end - 1].line < tk.line:
                    body_start = sig_end
                    break
                elif (
                    sig_end > cursor
                    and is_cmd_start(tokens, sig_end, depths, closes_attr)
                    and (
                        tk.kind == "HASH_CMD"
                        or (tk.kind == "SYMBOL" and tk.value == "@[")
                        or (tk.kind == "IDENT" and not tk.escaped and tk.value in TOP_LEVEL_CMD_HEADS)
                    )
                ):
                    break
            if tk.kind == "SYMBOL" and tk.value in OPEN_SET:
                depth += 1
            elif tk.kind == "SYMBOL" and tk.value in CLOSE_SET and depth > 0:
                depth -= 1
            sig_end += 1

        header_tokens = tokens[cursor:sig_end]
        colon_idx = find_top_level_colon_tokens(header_tokens)
        binders_tokens = header_tokens[:colon_idx] if colon_idx != -1 else []
        type_tokens = header_tokens[colon_idx + 1 :] if colon_idx != -1 else header_tokens

        if kind in ("theorem", "lemma"):
            theorems.append({
                "kind": kind,
                "name": name,
                "is_private": is_private,
                "line": decl_line,
                "binders_tokens": binders_tokens,
                "type_tokens": type_tokens,
                "header_tokens": header_tokens,
            })
        else:
            body_tokens: list[Token] = []
            if body_start != -1:
                b_end = body_start
                while b_end < n:
                    btk = tokens[b_end]
                    if (
                        b_end > body_start
                        and depths[b_end] == 0
                        and is_cmd_start(tokens, b_end, depths, closes_attr)
                        and (
                            btk.kind == "HASH_CMD"
                            or (btk.kind == "SYMBOL" and btk.value == "@[")
                            or (btk.kind == "IDENT" and not btk.escaped and btk.value in TOP_LEVEL_CMD_HEADS)
                        )
                    ):
                        break
                    b_end += 1
                body_tokens = tokens[body_start:b_end]
            short_name = qn["parts"][-1]
            entry = {
                "kind": kind,
                "name": name,
                "short_name": short_name,
                "is_private": is_private,
                "is_escaped_name": is_escaped_name,
                "line": decl_line,
                "binders_tokens": binders_tokens,
                "type_tokens": type_tokens,
                "body_tokens": body_tokens,
            }
            defs[name] = entry
            defs[short_name] = entry
            defs_by_short.setdefault(short_name, []).append(entry)
            defs_list.append(entry)

    return theorems, defs, defs_by_short, defs_list


def is_canonical_pure_init_nat_prime(def_entry: dict[str, Any]) -> bool:
    if def_entry["kind"] != "def" or def_entry["name"] != "Nat.Prime" or def_entry["is_escaped_name"]:
        return False
    groups = extract_binder_groups_from_tokens(def_entry["binders_tokens"])
    if len(groups) != 1 or groups[0]["kind"] != "(":
        return False
    c_idx = find_top_level_colon_tokens(groups[0]["tokens"])
    if c_idx != 1 or groups[0]["tokens"][0].kind != "IDENT":
        return False
    p_var = groups[0]["tokens"][0].value
    p_type = tokens_to_canonical_text(groups[0]["tokens"][2:])
    if p_type not in ("Nat", "ℕ"):
        return False
    ret_type = tokens_to_canonical_text(def_entry["type_tokens"])
    if ret_type != "Prop":
        return False
    body_canon = re.sub(r"\s+", " ", tokens_to_canonical_text(def_entry["body_tokens"]))
    esc = re.escape(p_var)
    canon_re = re.compile(
        rf"^2\s*(?:≤|<=)\s*{esc}\s*(?:∧|/\\)\s*(?:∀|forall)\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::\s*(?:Nat|ℕ))?\s*,\s*2\s*(?:≤|<=)\s*\1\s*(?:→|->)\s*\1\s*<\s*{esc}\s*(?:→|->)\s*(?:{esc}\s*%\s*\1\s*(?:≠|!=)\s*0|(?:¬|Not)\s*\(?\s*{esc}\s*%\s*\1\s*=\s*0\s*\)?)$"
    )
    return bool(canon_re.fullmatch(body_canon))


def validate_pure_init_nat_prime_defs(
    defs_list: list[dict[str, Any]], has_mathlib_import: bool, findings: list[dict[str, Any]]
) -> None:
    if has_mathlib_import:
        return
    for d in defs_list:
        if d["kind"] == "def" and d["name"] == "Nat.Prime" and not d["is_escaped_name"]:
            if is_canonical_pure_init_nat_prime(d):
                findings.append({
                    "code": "PURE_INIT_NAT_PRIME_DEF",
                    "severity": "warning",
                    "line": d["line"],
                    "detail": "Definition locale canonique de Nat.Prime en mode Init pur (sans Mathlib).",
                })
            else:
                findings.append({
                    "code": "RESERVED_NAME_SHADOWING",
                    "severity": "error",
                    "line": d["line"],
                    "detail": "Definition locale non canonique/piegee de Nat.Prime detectee.",
                })


def check_theorem_binder_shadowing(theorems: list[dict[str, Any]], findings: list[dict[str, Any]]) -> None:
    for thm in theorems:
        for g in extract_binder_groups_from_tokens(thm["binders_tokens"]):
            if g["kind"] == "[":
                continue
            c_idx = find_top_level_colon_tokens(g["tokens"])
            var_tokens = g["tokens"][:c_idx] if c_idx != -1 else g["tokens"]
            for vt in var_tokens:
                if vt.kind == "IDENT" and vt.value in BINDER_RESERVED_NAMES:
                    findings.append({
                        "code": "RESERVED_NAME_SHADOWING",
                        "severity": "error",
                        "line": vt.line or thm["line"],
                        "detail": f"Parametre de signature '{vt.value}' masque un symbole reserve dans {thm['name']}.",
                    })
        type_toks: list[Token] = thm["type_tokens"]
        for i in range(len(type_toks) - 1):
            if type_toks[i].kind == "IDENT" and not type_toks[i].escaped and type_toks[i].value == "let":
                nxt = type_toks[i + 1]
                if nxt.kind == "IDENT" and nxt.value in BINDER_RESERVED_NAMES:
                    findings.append({
                        "code": "RESERVED_NAME_SHADOWING",
                        "severity": "error",
                        "line": nxt.line or thm["line"],
                        "detail": f"Liaison let '{nxt.value}' masque un symbole reserve dans la signature de {thm['name']}.",
                    })


def check_deferred_local_instances(
    deferred_list: list[dict[str, Any]],
    defs_map: dict[str, dict[str, Any]],
    conjecture: str,
    findings: list[dict[str, Any]],
) -> None:
    for item in deferred_list:
        def_entry = defs_map.get(item["name"]) or defs_map.get(item["short_name"])
        if def_entry is not None:
            if any(t.kind == "IDENT" and t.value in CORE_POISONABLE_CLASSES for t in def_entry["type_tokens"]):
                check_decidable_instance_tokens(
                    def_entry["binders_tokens"]
                    + [Token("SYMBOL", ":", ":", item["line"], False, True)]
                    + def_entry["type_tokens"],
                    item["line"],
                    item["is_local_or_scoped"],
                    conjecture,
                    findings,
                )
        name_looks_dec = item["short_name"] in DECIDABLE_CLASS_NAMES or "decidable" in item["name"].lower()
        type_looks_dec = (
            any(t.kind == "IDENT" and t.value in DECIDABLE_CLASS_NAMES for t in def_entry["type_tokens"])
            if def_entry
            else False
        )
        if not name_looks_dec and not type_looks_dec:
            continue
        if item["is_local_or_scoped"]:
            findings.append({
                "code": "LOCAL_DECIDABLE_INSTANCE",
                "severity": "error",
                "line": item["line"],
                "detail": f"Attribut [local/scoped instance] sur la definition Decidable '{item['name']}' detecte.",
            })
        elif conjecture in ("collatz", "twin_primes"):
            findings.append({
                "code": "DECIDABLE_INSTANCE_OVERRIDE",
                "severity": "error",
                "line": item["line"],
                "detail": f"Attribut [instance] sur la definition Decidable '{item['name']}' interdit en mode {conjecture}.",
            })
        elif def_entry is not None:
            check_decidable_instance_tokens(
                def_entry["binders_tokens"]
                + [Token("SYMBOL", ":", ":", item["line"], False, True)]
                + def_entry["type_tokens"],
                item["line"],
                False,
                conjecture,
                findings,
            )


# --- Statement Fidelity (`collatz` & `twin_primes`) ---

STRICT_SIMPLE_NAT_BOUND_RE = re.compile(
    r"^(?:[A-Za-z_][A-Za-z0-9_']*\s*(?:≥|>=)\s*1|1\s*(?:≤|<=)\s*[A-Za-z_][A-Za-z0-9_']*|[A-Za-z_][A-Za-z0-9_']*\s*>\s*0|0\s*<\s*[A-Za-z_][A-Za-z0-9_']*|[A-Za-z_][A-Za-z0-9_']*\s*(?:≠|!=)\s*0|0\s*(?:≠|!=)\s*[A-Za-z_][A-Za-z0-9_']*)$"
)
NAT_TYPE_RE = re.compile(r"^(?:Nat|ℕ|PNat|ℕ\+)$")
STRICT_NAT_TYPE_RE = re.compile(r"^(?:Nat|ℕ)$")


def extract_simple_nat_bound_var(bound_text: str) -> str | None:
    for pat in (
        r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:≥|>=)\s*1$",
        r"^1\s*(?:≤|<=)\s*([A-Za-z_][A-Za-z0-9_']*)$",
        r"^([A-Za-z_][A-Za-z0-9_']*)\s*>\s*0$",
        r"^0\s*<\s*([A-Za-z_][A-Za-z0-9_']*)$",
        r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:≠|!=)\s*0$",
        r"^0\s*(?:≠|!=)\s*([A-Za-z_][A-Za-z0-9_']*)$",
    ):
        m = re.fullmatch(pat, bound_text)
        if m:
            return m.group(1)
    return None


def is_allowed_binder_for_conjecture(
    group: dict[str, Any], conjecture: str, bound_nat_vars: set[str] | None = None
) -> bool:
    if group["kind"] not in ("(", "{"):
        return False
    c_idx = find_top_level_colon_tokens(group["tokens"])
    if c_idx == -1:
        if conjecture == "collatz":
            whole_text = re.sub(r"\s+", " ", tokens_to_canonical_text(strip_outer_parens_tokens(group["tokens"])))
            return bool(STRICT_SIMPLE_NAT_BOUND_RE.fullmatch(whole_text))
        return False
    type_text = re.sub(r"\s+", " ", tokens_to_canonical_text(strip_outer_parens_tokens(group["tokens"][c_idx + 1 :])))
    if conjecture == "collatz":
        if NAT_TYPE_RE.fullmatch(type_text):
            return True
        b_var = extract_simple_nat_bound_var(type_text)
        if b_var is not None:
            return bound_nat_vars is None or b_var in bound_nat_vars
        return False
    if conjecture == "twin_primes":
        return bool(STRICT_NAT_TYPE_RE.fullmatch(type_text))
    return False


def split_outer_forall_tokens(toks: list[Token]) -> tuple[list[Token], list[Token]] | None:
    cur = strip_outer_parens_tokens(toks)
    if not cur:
        return None
    if not (cur[0].value == "∀" or (cur[0].kind == "IDENT" and not cur[0].escaped and cur[0].value == "forall")):
        return None
    depth = 0
    for i in range(1, len(cur)):
        t = cur[i]
        if depth == 0 and t.kind == "SYMBOL" and t.value == ",":
            return cur[1:i], cur[i + 1 :]
        if t.kind == "SYMBOL" and t.value in OPEN_SET:
            depth += 1
        elif t.kind == "SYMBOL" and t.value in CLOSE_SET and depth > 0:
            depth -= 1
    return None


def split_first_top_level_arrow_tokens(toks: list[Token]) -> tuple[list[Token], list[Token]] | None:
    cur = strip_outer_parens_tokens(toks)
    depth = 0
    for i, t in enumerate(cur):
        if depth == 0:
            if t.value == "∃" or (t.kind == "IDENT" and not t.escaped and t.value == "exists"):
                return None
            if t.kind == "SYMBOL" and t.value in ("→", "->"):
                return cur[:i], cur[i + 1 :]
        if t.kind == "SYMBOL" and t.value in OPEN_SET:
            depth += 1
        elif t.kind == "SYMBOL" and t.value in CLOSE_SET and depth > 0:
            depth -= 1
    return None


def inspect_type_prefix_for_hidden_hypotheses(
    type_tokens: list[Token],
    conjecture: str,
    theorem_line: int,
    findings: list[dict[str, Any]],
    initial_bound_nat_vars: set[str] | None = None,
) -> tuple[list[Token], list[str], set[str]]:
    cursor = strip_outer_parens_tokens(type_tokens)
    universal_vars: list[str] = []
    bound_nat_vars: set[str] = set(initial_bound_nat_vars) if initial_bound_nat_vars is not None else set()
    antecedent_texts: set[str] = set()
    safety = 0

    while cursor and safety < 32:
        safety += 1
        cursor = strip_outer_parens_tokens(cursor)
        f_split = split_outer_forall_tokens(cursor)
        if f_split is not None:
            b_toks, body_toks = f_split
            has_br = any(t.kind == "SYMBOL" and t.value in ("(", "{", "[", "{{", "⦃") for t in b_toks)
            if has_br:
                for group in extract_binder_groups_from_tokens(b_toks):
                    if not is_allowed_binder_for_conjecture(group, conjecture, bound_nat_vars):
                        findings.append({
                            "code": "HIDDEN_EXTERNAL_HYPOTHESIS",
                            "severity": "error",
                            "line": theorem_line,
                            "detail": f"Parametre externe non standard detecte dans le quantificateur de signature : {tokens_to_canonical_text(group['tokens'])}.",
                        })
                    else:
                        c_idx = find_top_level_colon_tokens(group["tokens"])
                        if c_idx == -1:
                            first_id = next((vt for vt in group["tokens"] if vt.kind == "IDENT"), None)
                            if first_id:
                                universal_vars.append(first_id.value)
                                bound_nat_vars.add(first_id.value)
                            antecedent_texts.add(tokens_to_canonical_text(strip_outer_parens_tokens(group["tokens"])))
                        else:
                            t_txt = re.sub(r"\s+", " ", tokens_to_canonical_text(strip_outer_parens_tokens(group["tokens"][c_idx + 1 :])))
                            if NAT_TYPE_RE.fullmatch(t_txt):
                                for vt in group["tokens"][:c_idx]:
                                    if vt.kind == "IDENT":
                                        universal_vars.append(vt.value)
                                        bound_nat_vars.add(vt.value)
                            else:
                                antecedent_texts.add(t_txt)
            else:
                fake_group = {"kind": "(", "tokens": b_toks, "line": theorem_line}
                if not is_allowed_binder_for_conjecture(fake_group, conjecture, bound_nat_vars):
                    findings.append({
                        "code": "HIDDEN_EXTERNAL_HYPOTHESIS",
                        "severity": "error",
                        "line": theorem_line,
                        "detail": f"Parametre externe non standard detecte dans le quantificateur de signature : {tokens_to_canonical_text(b_toks)}.",
                    })
                else:
                    c_idx = find_top_level_colon_tokens(b_toks)
                    if c_idx == -1:
                        first_id = next((vt for vt in b_toks if vt.kind == "IDENT"), None)
                        if first_id:
                            universal_vars.append(first_id.value)
                            bound_nat_vars.add(first_id.value)
                        antecedent_texts.add(tokens_to_canonical_text(strip_outer_parens_tokens(b_toks)))
                    else:
                        t_txt = re.sub(r"\s+", " ", tokens_to_canonical_text(strip_outer_parens_tokens(b_toks[c_idx + 1 :])))
                        if NAT_TYPE_RE.fullmatch(t_txt):
                            for vt in b_toks[:c_idx]:
                                if vt.kind == "IDENT":
                                    universal_vars.append(vt.value)
                                    bound_nat_vars.add(vt.value)
                        else:
                            antecedent_texts.add(t_txt)
            cursor = body_toks
            continue

        a_split = split_first_top_level_arrow_tokens(cursor)
        if a_split is not None:
            ant_toks, con_toks = a_split
            ant_clean = re.sub(r"\s+", " ", tokens_to_canonical_text(strip_outer_parens_tokens(ant_toks)))
            antecedent_texts.add(ant_clean)
            b_var = extract_simple_nat_bound_var(ant_clean)
            allowed = conjecture == "collatz" and b_var is not None and b_var in bound_nat_vars
            if not allowed:
                findings.append({
                    "code": "HIDDEN_EXTERNAL_HYPOTHESIS",
                    "severity": "error",
                    "line": theorem_line,
                    "detail": f"Hypothese conditionnelle externe detectee en antecedente de signature : {ant_clean}.",
                })
            cursor = con_toks
            continue

        break

    return strip_outer_parens_tokens(cursor), universal_vars, antecedent_texts


def extract_existential_parts(toks: list[Token]) -> dict[str, Any] | None:
    cur = strip_outer_parens_tokens(toks)
    if not cur:
        return None
    if not (cur[0].value == "∃" or (cur[0].kind == "IDENT" and not cur[0].escaped and cur[0].value == "exists")):
        return None
    depth = 0
    for i in range(1, len(cur)):
        t = cur[i]
        if depth == 0 and t.kind == "SYMBOL" and t.value == ",":
            binders_slice = cur[1:i]
            vars_list: list[str] = []
            has_br = any(x.kind == "SYMBOL" and x.value in ("(", "{", "[", "{{", "⦃") for x in binders_slice)
            if has_br:
                for g in extract_binder_groups_from_tokens(binders_slice):
                    c_idx = find_top_level_colon_tokens(g["tokens"])
                    v_slice = g["tokens"][:c_idx] if c_idx != -1 else g["tokens"]
                    for vt in v_slice:
                        if vt.kind == "IDENT":
                            vars_list.append(vt.value)
            else:
                c_idx = find_top_level_colon_tokens(binders_slice)
                v_slice = binders_slice[:c_idx] if c_idx != -1 else binders_slice
                for vt in v_slice:
                    if vt.kind == "IDENT":
                        vars_list.append(vt.value)
                    elif vt.kind == "SYMBOL" and vt.value in ("≥", ">=", ">", "≤", "<=", "<", "≠", "!="):
                        break
            return {
                "vars": vars_list,
                "binders_slice": binders_slice,
                "body_tokens": strip_outer_parens_tokens(cur[i + 1 :]),
            }
        if t.kind == "SYMBOL" and t.value in OPEN_SET:
            depth += 1
        elif t.kind == "SYMBOL" and t.value in CLOSE_SET and depth > 0:
            depth -= 1
    return None


def is_trivial_prop_expr(
    toks: list[Token],
    trivial_aliases: frozenset[str] = frozenset(),
    antecedent_texts: frozenset[str] = frozenset(),
) -> bool:
    cur = strip_outer_parens_tokens(toks)
    if not cur:
        return False
    cur_canon = re.sub(r"\s+", " ", tokens_to_canonical_text(cur))
    if antecedent_texts and cur_canon in antecedent_texts:
        return True
    # Unwrap leading `let x [: T] := val ; body` or newline-separated body
    if cur[0].kind == "IDENT" and not cur[0].escaped and cur[0].value == "let" and len(cur) >= 4:
        var_name = cur[1].value if cur[1].kind == "IDENT" else None
        assign_idx = next((idx for idx, t in enumerate(cur) if t.kind == "SYMBOL" and t.value == ":="), -1)
        if assign_idx != -1:
            sep_idx = -1
            d = 0
            for k in range(assign_idx + 1, len(cur)):
                if d == 0 and cur[k].kind == "SYMBOL" and cur[k].value == ";":
                    sep_idx = k
                    break
                if d == 0 and k > assign_idx + 1 and cur[k].line > cur[k - 1].line:
                    sep_idx = k - 1
                    break
                if cur[k].kind == "SYMBOL" and cur[k].value in OPEN_SET:
                    d += 1
                elif cur[k].kind == "SYMBOL" and cur[k].value in CLOSE_SET and d > 0:
                    d -= 1
            if sep_idx != -1:
                rhs_slice = cur[assign_idx + 1 : sep_idx] if cur[sep_idx].value == ";" else cur[assign_idx + 1 : sep_idx + 1]
                body_slice = cur[sep_idx + 1 :]
                next_aliases = trivial_aliases | ({var_name} if (var_name and is_trivial_def_body(rhs_slice)) else set())
                if body_slice:
                    return is_trivial_prop_expr(body_slice, next_aliases, antecedent_texts)
    if len(cur) == 1 and cur[0].kind == "IDENT" and (cur[0].value == "True" or cur[0].value in trivial_aliases):
        return True
    # Set-builder predicate inside `Set.Infinite {p | <pred>}`
    for i, t in enumerate(cur):
        if t.kind == "SYMBOL" and t.value == "{":
            close_b = find_matching_bracket(cur, i)
            if close_b != -1:
                inner = cur[i + 1 : close_b]
                bar_idx = next((idx for idx, x in enumerate(inner) if x.kind == "SYMBOL" and x.value == "|"), -1)
                if bar_idx != -1 and is_trivial_prop_expr(inner[bar_idx + 1 :], trivial_aliases, antecedent_texts):
                    return True
    if (
        len(cur) == 2
        and ((cur[0].kind == "SYMBOL" and cur[0].value == "¬") or (cur[0].kind == "IDENT" and cur[0].value == "Not"))
        and cur[1].kind == "IDENT"
        and cur[1].value == "False"
    ):
        return True

    depth = 0
    for i, t in enumerate(cur):
        if depth == 0 and t.kind == "SYMBOL" and t.value in ("∨", "\\/"):
            if is_trivial_prop_expr(cur[:i], trivial_aliases, antecedent_texts) or is_trivial_prop_expr(
                cur[i + 1 :], trivial_aliases, antecedent_texts
            ):
                return True
        if t.kind == "SYMBOL" and t.value in OPEN_SET:
            depth += 1
        elif t.kind == "SYMBOL" and t.value in CLOSE_SET and depth > 0:
            depth -= 1

    depth = 0
    for i, t in enumerate(cur):
        if depth == 0 and t.kind == "SYMBOL" and t.value == "=":
            lhs = tokens_to_canonical_text(strip_outer_parens_tokens(cur[:i]))
            rhs = tokens_to_canonical_text(strip_outer_parens_tokens(cur[i + 1 :]))
            if lhs and lhs == rhs:
                return True
        if depth == 0 and t.kind == "SYMBOL" and t.value in ("≥", ">="):
            rhs = tokens_to_canonical_text(strip_outer_parens_tokens(cur[i + 1 :]))
            if rhs == "0":
                return True
        if depth == 0 and t.kind == "SYMBOL" and t.value in ("≤", "<="):
            lhs = tokens_to_canonical_text(strip_outer_parens_tokens(cur[:i]))
            if lhs == "0":
                return True
        if t.kind == "SYMBOL" and t.value in OPEN_SET:
            depth += 1
        elif t.kind == "SYMBOL" and t.value in CLOSE_SET and depth > 0:
            depth -= 1

    ex = extract_existential_parts(cur)
    if ex is not None:
        if is_trivial_prop_expr(ex["body_tokens"], trivial_aliases, antecedent_texts):
            return True
        if len(ex["vars"]) == 1:
            v = ex["vars"][0]
            body = ex["body_tokens"]
            if not any(t.kind == "IDENT" and t.value == v for t in body):
                return True
            d2 = 0
            eq_idx = -1
            has_conj = False
            for idx_b, tb in enumerate(body):
                if d2 == 0 and tb.kind == "SYMBOL" and tb.value in ("∧", "/\\"):
                    has_conj = True
                if d2 == 0 and tb.kind == "SYMBOL" and tb.value == "=":
                    eq_idx = idx_b
                if tb.kind == "SYMBOL" and tb.value in OPEN_SET:
                    d2 += 1
                elif tb.kind == "SYMBOL" and tb.value in CLOSE_SET and d2 > 0:
                    d2 -= 1
            if not has_conj and eq_idx != -1:
                lhs_t = strip_outer_parens_tokens(body[:eq_idx])
                rhs_t = strip_outer_parens_tokens(body[eq_idx + 1 :])
                if len(lhs_t) == 1 and lhs_t[0].kind == "IDENT" and lhs_t[0].value == v and not any(t.kind == "IDENT" and t.value == v for t in rhs_t):
                    return True
                if len(rhs_t) == 1 and rhs_t[0].kind == "IDENT" and rhs_t[0].value == v and not any(t.kind == "IDENT" and t.value == v for t in lhs_t):
                    return True

    depth = 0
    for i, t in enumerate(cur):
        if depth == 0 and t.kind == "SYMBOL" and t.value in ("∧", "/\\"):
            if is_chained_arrow_tautology(cur[:i]) or is_chained_arrow_tautology(cur[i + 1 :]):
                return True
        if t.kind == "SYMBOL" and t.value in OPEN_SET:
            depth += 1
        elif t.kind == "SYMBOL" and t.value in CLOSE_SET and depth > 0:
            depth -= 1

    if is_chained_arrow_tautology(cur):
        return True
    arr = split_first_top_level_arrow_tokens(cur)
    if arr is not None:
        ant_txt = tokens_to_canonical_text(strip_outer_parens_tokens(arr[0]))
        con_txt = tokens_to_canonical_text(strip_outer_parens_tokens(arr[1]))
        if ant_txt and ant_txt == con_txt:
            return True
        if is_trivial_prop_expr(arr[1], trivial_aliases, antecedent_texts):
            return True
    return False


def is_chained_arrow_tautology(toks: list[Token]) -> bool:
    cur = strip_outer_parens_tokens(toks)
    ants: set[str] = set()
    steps = 0
    while steps < 16:
        arr = split_first_top_level_arrow_tokens(cur)
        if arr is None:
            break
        steps += 1
        ants.add(re.sub(r"\s+", " ", tokens_to_canonical_text(strip_outer_parens_tokens(arr[0]))))
        cur = strip_outer_parens_tokens(arr[1])
    if steps == 0:
        return False
    concl = re.sub(r"\s+", " ", tokens_to_canonical_text(cur))
    return concl in ants or concl == "True"


def has_vacuous_existential_implication(toks: list[Token]) -> bool:
    cur = strip_outer_parens_tokens(toks)
    if not cur:
        return False
    if not (cur[0].value == "∃" or (cur[0].kind == "IDENT" and not cur[0].escaped and cur[0].value == "exists")):
        return False
    depth = 0
    for i in range(1, len(cur)):
        t = cur[i]
        if depth == 0 and t.kind == "SYMBOL" and t.value == ",":
            body = strip_outer_parens_tokens(cur[i + 1 :])
            if split_first_top_level_arrow_tokens(body) is not None:
                return True
            return has_vacuous_existential_implication(body)
        if t.kind == "SYMBOL" and t.value in OPEN_SET:
            depth += 1
        elif t.kind == "SYMBOL" and t.value in CLOSE_SET and depth > 0:
            depth -= 1
    return False


def has_self_division(toks: list[Token]) -> bool:
    n = len(toks)
    for i in range(1, n - 1):
        if toks[i].kind != "SYMBOL" or toks[i].value != "/":
            continue
        left_text: str | None = None
        if toks[i - 1].kind == "IDENT":
            left_text = toks[i - 1].value
        elif toks[i - 1].kind == "SYMBOL" and toks[i - 1].value == ")":
            d = 0
            for j in range(i - 1, -1, -1):
                if toks[j].kind == "SYMBOL" and toks[j].value == ")":
                    d += 1
                elif toks[j].kind == "SYMBOL" and toks[j].value == "(":
                    d -= 1
                    if d == 0:
                        left_text = tokens_to_canonical_text(strip_outer_parens_tokens(toks[j:i]))
                        break
        right_text: str | None = None
        if toks[i + 1].kind == "IDENT":
            right_text = toks[i + 1].value
        elif toks[i + 1].kind == "SYMBOL" and toks[i + 1].value == "(":
            close_idx = find_matching_bracket(toks, i + 1)
            if close_idx != -1:
                right_text = tokens_to_canonical_text(strip_outer_parens_tokens(toks[i + 1 : close_idx + 1]))
        if left_text and right_text and left_text == right_text:
            return True
    return False


def has_degenerate_div_by_zero(toks: list[Token]) -> bool:
    n = len(toks)
    for i in range(n - 1):
        if toks[i].kind != "SYMBOL" or toks[i].value != "/":
            continue
        nxt = toks[i + 1]
        if nxt.kind == "NUMBER" and nxt.value == "0":
            return True
        if nxt.kind == "SYMBOL" and nxt.value == "(":
            close_idx = find_matching_bracket(toks, i + 1)
            if close_idx != -1:
                inner = strip_outer_parens_tokens(toks[i + 2 : close_idx])
                if len(inner) == 1 and inner[0].kind == "NUMBER" and inner[0].value == "0":
                    return True
                if len(inner) == 3 and inner[1].kind == "SYMBOL" and inner[1].value == "-" and inner[0].value == inner[2].value:
                    return True
    return False


def has_zero_base_case_returning_zero(def_entry: dict[str, Any]) -> bool:
    toks: list[Token] = def_entry["body_tokens"]
    n = len(toks)
    for i in range(n - 3):
        if toks[i].kind == "SYMBOL" and toks[i].value == "|":
            arrow_idx = -1
            for j in range(i + 1, min(n, i + 12)):
                if toks[j].kind == "SYMBOL" and toks[j].value == "=>":
                    arrow_idx = j
                    break
                if toks[j].kind == "SYMBOL" and toks[j].value == "|":
                    break
            if arrow_idx != -1 and arrow_idx + 1 < n:
                pat = toks[i + 1 : arrow_idx]
                has_zero_pat = any(x.kind == "NUMBER" and x.value == "0" for x in pat)
                rhs_tok = toks[arrow_idx + 1]
                rhs_ended = arrow_idx + 2 >= n or toks[arrow_idx + 2].line > rhs_tok.line or toks[arrow_idx + 2].value == "|"
                if has_zero_pat and rhs_tok.kind == "NUMBER" and rhs_tok.value == "0" and rhs_ended:
                    return True
    return False


def is_trivial_def_body(body_tokens: list[Token]) -> bool:
    cur = strip_outer_parens_tokens(body_tokens)
    if not cur:
        return False
    safety = 0
    while cur and safety < 8 and cur[0].value in ("fun", "λ"):
        safety += 1
        arrow_idx = next((idx for idx, t in enumerate(cur) if t.kind == "SYMBOL" and t.value == "=>"), -1)
        if arrow_idx == -1:
            break
        cur = strip_outer_parens_tokens(cur[arrow_idx + 1 :])
    if len(cur) == 1 and cur[0].kind == "NUMBER" and cur[0].value in ("0", "1"):
        return True
    if has_self_division(cur):
        return True
    return is_trivial_prop_expr(cur)


def collect_referenced_defs(
    start_tokens: list[Token], defs_map: dict[str, dict[str, Any]], max_depth: int = 3
) -> list[dict[str, Any]]:
    seen: set[str] = set()
    collected: list[dict[str, Any]] = []
    frontier = start_tokens
    for _ in range(max_depth):
        if not frontier:
            break
        next_frontier: list[Token] = []
        i = 0
        while i < len(frontier):
            if frontier[i].kind != "IDENT":
                i += 1
                continue
            qn = read_qualified_name(frontier, i)
            if not qn:
                i += 1
                continue
            entry = defs_map.get(qn["full"]) or defs_map.get(qn["parts"][-1])
            if entry and entry["name"] not in seen:
                seen.add(entry["name"])
                collected.append(entry)
                next_frontier.extend(entry["body_tokens"])
            i = qn["end_idx"]
        frontier = next_frontier
    return collected


def count_prime_mentions(toks: list[Token]) -> int:
    count = 0
    i = 0
    while i < len(toks):
        if toks[i].kind != "IDENT":
            i += 1
            continue
        qn = read_qualified_name(toks, i)
        if not qn:
            i += 1
            continue
        if qn["full"] in ("Nat.Prime", "Prime") or qn["parts"][-1] == "Prime":
            count += 1
        i = qn["end_idx"]
    return count


def has_gap_two_pattern(toks: list[Token]) -> bool:
    n = len(toks)
    for i, t in enumerate(toks):
        if t.kind == "SYMBOL" and t.value == "+":
            if i + 1 < n and toks[i + 1].kind == "NUMBER" and toks[i + 1].value == "2":
                return True
            if i > 0 and toks[i - 1].kind == "NUMBER" and toks[i - 1].value == "2":
                return True
        if t.kind == "SYMBOL" and t.value == "=":
            if i + 1 < n and toks[i + 1].kind == "NUMBER" and toks[i + 1].value == "2":
                return True
            if i > 0 and toks[i - 1].kind == "NUMBER" and toks[i - 1].value == "2":
                return True
        if (
            t.kind == "IDENT"
            and t.value == "succ"
            and i + 2 < n
            and toks[i + 1].kind == "SYMBOL"
            and toks[i + 1].value == "."
            and toks[i + 2].kind == "IDENT"
            and toks[i + 2].value == "succ"
        ):
            return True
    return False


def has_lower_bound_on_existential(core_tokens: list[Token], universal_vars: list[str]) -> bool:
    if not universal_vars:
        return False
    u_set = set(universal_vars)
    ex = extract_existential_parts(core_tokens)
    e_set = set(ex["vars"]) if ex else set()
    n = len(core_tokens)
    paren_depth = 0
    guarded_arrow_depth = -1
    for i, t in enumerate(core_tokens):
        if t.kind == "SYMBOL" and t.value in OPEN_SET:
            paren_depth += 1
            continue
        if t.kind == "SYMBOL" and t.value in CLOSE_SET:
            if paren_depth == guarded_arrow_depth:
                guarded_arrow_depth = -1
            if paren_depth > 0:
                paren_depth -= 1
            continue
        if t.kind == "SYMBOL" and t.value in ("→", "->"):
            if paren_depth > 0 and guarded_arrow_depth == -1:
                guarded_arrow_depth = paren_depth
            continue
        if guarded_arrow_depth != -1:
            continue
        if t.kind == "SYMBOL" and t.value in ("≤", "<=", "<"):
            if (
                i > 0
                and i + 1 < n
                and core_tokens[i - 1].kind == "IDENT"
                and core_tokens[i - 1].value in u_set
                and core_tokens[i + 1].kind == "IDENT"
                and (core_tokens[i + 1].value in e_set if e_set else core_tokens[i + 1].value != core_tokens[i - 1].value)
            ):
                return True
        if t.kind == "SYMBOL" and t.value in ("≥", ">=", ">"):
            if (
                i > 0
                and i + 1 < n
                and core_tokens[i + 1].kind == "IDENT"
                and core_tokens[i + 1].value in u_set
                and core_tokens[i - 1].kind == "IDENT"
                and (core_tokens[i - 1].value in e_set if e_set else core_tokens[i - 1].value != core_tokens[i + 1].value)
            ):
                return True
    return False


def has_only_constant_prime_arguments(toks: list[Token]) -> bool:
    prime_apps = 0
    var_prime_apps = 0
    i = 0
    n = len(toks)
    while i < n:
        if toks[i].kind != "IDENT":
            i += 1
            continue
        qn = read_qualified_name(toks, i)
        if not qn:
            i += 1
            continue
        if qn["full"] in ("Nat.Prime", "Prime") or qn["parts"][-1] == "Prime":
            prime_apps += 1
            arg_idx = qn["end_idx"]
            if arg_idx < n:
                arg_tok = toks[arg_idx]
                if arg_tok.kind == "IDENT":
                    var_prime_apps += 1
                elif arg_tok.kind == "SYMBOL" and arg_tok.value == "(":
                    close_idx = find_matching_bracket(toks, arg_idx)
                    inner = toks[arg_idx + 1 : close_idx] if close_idx != -1 else toks[arg_idx + 1 :]
                    if any(x.kind == "IDENT" for x in inner):
                        var_prime_apps += 1
        i = qn["end_idx"]
    return prime_apps > 0 and var_prime_apps == 0


def select_main_theorem(theorems: list[dict[str, Any]], conjecture: str) -> dict[str, Any] | None:
    if not theorems:
        return None
    if conjecture == "generic":
        only_thms = [t for t in theorems if t["kind"] == "theorem"]
        return only_thms[-1] if only_thms else theorems[-1]
    pat = re.compile(r"collatz", re.I) if conjecture == "collatz" else re.compile(r"(?:twin|jumeau)", re.I)
    matching = [t for t in theorems if pat.search(t["name"])]
    if matching:
        public_matching = [t for t in matching if not t.get("is_private")]
        return public_matching[-1] if public_matching else matching[-1]
    public_any = [t for t in theorems if not t.get("is_private")]
    return public_any[-1] if public_any else theorems[-1]


def check_statement_fidelity(
    theorems: list[dict[str, Any]],
    defs_map: dict[str, dict[str, Any]],
    defs_by_short: dict[str, list[dict[str, Any]]],
    conjecture: str,
    findings: list[dict[str, Any]],
) -> str | None:
    main_thm = select_main_theorem(theorems, conjecture)
    if conjecture == "generic":
        return main_thm["name"] if main_thm else None

    if not main_thm:
        findings.append({
            "code": "MISSING_MAIN_THEOREM",
            "severity": "error",
            "line": 1,
            "detail": "Aucun theoreme principal (theorem/lemma) trouve dans la source Lean.",
        })
        return None

    top_binders = extract_binder_groups_from_tokens(main_thm["binders_tokens"])
    universal_vars: list[str] = []
    bound_nat_vars: set[str] = set()
    binder_antecedents: set[str] = set()
    for group in top_binders:
        if not is_allowed_binder_for_conjecture(group, conjecture, bound_nat_vars):
            findings.append({
                "code": "HIDDEN_EXTERNAL_HYPOTHESIS",
                "severity": "error",
                "line": main_thm["line"],
                "detail": f"Parametre externe non standard dans la signature de {main_thm['name']} : {tokens_to_canonical_text(group['tokens'])}.",
            })
        else:
            c_idx = find_top_level_colon_tokens(group["tokens"])
            if c_idx == -1:
                first_id = next((vt for vt in group["tokens"] if vt.kind == "IDENT"), None)
                if first_id:
                    universal_vars.append(first_id.value)
                    bound_nat_vars.add(first_id.value)
                binder_antecedents.add(tokens_to_canonical_text(strip_outer_parens_tokens(group["tokens"])))
            else:
                t_txt = re.sub(r"\s+", " ", tokens_to_canonical_text(strip_outer_parens_tokens(group["tokens"][c_idx + 1 :])))
                if NAT_TYPE_RE.fullmatch(t_txt):
                    for vt in group["tokens"][:c_idx]:
                        if vt.kind == "IDENT":
                            universal_vars.append(vt.value)
                            bound_nat_vars.add(vt.value)
                else:
                    binder_antecedents.add(t_txt)

    core_conclusion, type_univ_vars, ant_texts = inspect_type_prefix_for_hidden_hypotheses(
        main_thm["type_tokens"], conjecture, main_thm["line"], findings, bound_nat_vars
    )
    all_univ_vars = universal_vars + type_univ_vars
    all_antecedents = frozenset(binder_antecedents | ant_texts)

    ref_defs = collect_referenced_defs(main_thm["type_tokens"], defs_map, 3)
    for rd in ref_defs:
        dups = defs_by_short.get(rd["short_name"], [])
        if len(dups) > 1:
            findings.append({
                "code": "LOCAL_DEFINITION_SHADOWING",
                "severity": "error",
                "line": rd["line"],
                "detail": f"Definition locale '{rd['short_name']}' redefinie/masquee plusieurs fois dans le meme fichier ({len(dups)} definitions).",
            })
        if is_trivial_def_body(rd["body_tokens"]):
            findings.append({
                "code": "TRIVIAL_DEFINITION_BODY",
                "severity": "error",
                "line": rd["line"],
                "detail": f"Definition locale '{rd['name']}' referencee par {main_thm['name']} possede un corps trivial/degenere.",
            })
        if has_degenerate_div_by_zero(rd["body_tokens"]):
            findings.append({
                "code": "DEGENERATE_DIV_BY_ZERO",
                "severity": "error",
                "line": rd["line"],
                "detail": f"Division degeneree par 0 (x / 0 ou x / (k - k)) dans la definition '{rd['name']}' referencee par {main_thm['name']}.",
            })
    if has_degenerate_div_by_zero(main_thm["type_tokens"]):
        findings.append({
            "code": "DEGENERATE_DIV_BY_ZERO",
            "severity": "error",
            "line": main_thm["line"],
            "detail": f"Division degeneree par 0 dans la signature de {main_thm['name']}.",
        })

    ex_parts = extract_existential_parts(core_conclusion)
    if ex_parts and len(ex_parts["vars"]) >= 1:
        ex_body = ex_parts["body_tokens"]
        ends_eq_zero = (
            (len(ex_body) >= 3 and ex_body[-2].value == "=" and ex_body[-1].value == "0")
            or (len(ex_body) >= 3 and ex_body[0].value == "0" and ex_body[1].value == "=")
        )
        if ends_eq_zero and any(has_zero_base_case_returning_zero(rd) for rd in ref_defs):
            findings.append({
                "code": "TRIVIAL_BASE_CASE_WITNESS",
                "severity": "error",
                "line": main_thm["line"],
                "detail": "Conclusion existentielle '= 0' satisfaite trivialement au cas de base 0 par une definition locale (ex. sInfNat 0 = 0).",
            })

    if is_trivial_prop_expr(core_conclusion, frozenset(), all_antecedents):
        findings.append({
            "code": "TRIVIAL_STATEMENT",
            "severity": "error",
            "line": main_thm["line"],
            "detail": f"Conclusion triviale/tautologique detectee dans {main_thm['name']}.",
        })
    if has_vacuous_existential_implication(core_conclusion):
        findings.append({
            "code": "VACUOUS_EXISTENTIAL_IMPLICATION",
            "severity": "error",
            "line": main_thm["line"],
            "detail": f"Implication vacuous (∃ x, A → B au lieu de ∧) detectee dans {main_thm['name']}.",
        })

    sig_all = main_thm["binders_tokens"] + main_thm["type_tokens"]
    expanded = list(main_thm["type_tokens"])
    for rd in ref_defs:
        expanded.extend(rd["body_tokens"])

    has_univ_binder = any(is_allowed_binder_for_conjecture(g, conjecture) for g in top_binders)
    has_univ = (
        any(t.value == "∀" or (t.kind == "IDENT" and not t.escaped and t.value == "forall") for t in main_thm["type_tokens"])
        or has_univ_binder
    )
    has_exist = any(t.value == "∃" or (t.kind == "IDENT" and not t.escaped and t.value == "exists") for t in expanded)
    has_set_inf = any(t.kind == "IDENT" and t.value == "Infinite" for t in main_thm["type_tokens"])
    has_nat = any(t.kind == "IDENT" and t.value in ("Nat", "ℕ", "PNat") for t in sig_all)
    has_strict_nat = any(t.kind == "IDENT" and t.value in ("Nat", "ℕ") for t in sig_all)

    if conjecture == "collatz":
        if not has_univ:
            findings.append({
                "code": "MISSING_EXPECTED_QUANTIFIER",
                "severity": "error",
                "line": main_thm["line"],
                "detail": "Quantificateur universel (∀) attendu dans l'enonce de Collatz.",
            })
        if not has_nat:
            findings.append({
                "code": "MISSING_EXPECTED_DOMAIN",
                "severity": "error",
                "line": main_thm["line"],
                "detail": "Domaine Nat/PNat attendu dans l'enonce de Collatz.",
            })
        if all_univ_vars and core_conclusion:
            if not any(any(t.kind == "IDENT" and t.value == uv for t in core_conclusion) for uv in all_univ_vars):
                findings.append({
                    "code": "UNUSED_UNIVERSAL_VARIABLE",
                    "severity": "error",
                    "line": main_thm["line"],
                    "detail": f"Variable universelle ({', '.join(all_univ_vars)}) inutilisee dans la conclusion de {main_thm['name']}.",
                })
            elif ex_parts is not None:
                ex_body = ex_parts["body_tokens"]
                for uv in all_univ_vars:
                    occ_indices = [idx for idx, tk in enumerate(ex_body) if tk.kind == "IDENT" and tk.value == uv]
                    if occ_indices and all(
                        idx + 2 < len(ex_body)
                        and ex_body[idx + 1].kind == "SYMBOL"
                        and ex_body[idx + 1].value == "%"
                        and ex_body[idx + 2].kind == "NUMBER"
                        for idx in occ_indices
                    ):
                        findings.append({
                            "code": "SCOPE_MISMATCH_MODULO_COLLAPSE",
                            "severity": "error",
                            "line": main_thm["line"],
                            "detail": f"Variable universelle '{uv}' reduite modulo une constante ({uv} % ...) : domaine fini masque sous un ∀.",
                        })
    elif conjecture == "twin_primes":
        if not has_set_inf and (not has_univ or not has_exist):
            findings.append({
                "code": "MISSING_EXPECTED_QUANTIFIER",
                "severity": "error",
                "line": main_thm["line"],
                "detail": "Quantificateurs attendus (∀ ... ∃ ... ou Set.Infinite) absents de l'enonce des premiers jumeaux.",
            })
        if not has_strict_nat:
            findings.append({
                "code": "MISSING_EXPECTED_DOMAIN",
                "severity": "error",
                "line": main_thm["line"],
                "detail": "Domaine Nat attendu dans l'enonce des premiers jumeaux.",
            })
        prime_count = count_prime_mentions(expanded)
        if prime_count == 0:
            findings.append({
                "code": "MISSING_PRIMALITY_PREDICATE",
                "severity": "error",
                "line": main_thm["line"],
                "detail": "Predicat de primalite (Nat.Prime) attendu dans l'enonce des premiers jumeaux.",
            })
        elif prime_count < 2 or not has_gap_two_pattern(expanded):
            findings.append({
                "code": "TWIN_PRIMES_GAP_MISSING",
                "severity": "error",
                "line": main_thm["line"],
                "detail": "Structure de paire de premiers jumeaux (deux predicats Prime + ecart 2) absente de l'enonce.",
            })
        elif has_only_constant_prime_arguments(expanded):
            findings.append({
                "code": "TWIN_PRIMES_CONSTANT_WITNESS",
                "severity": "error",
                "line": main_thm["line"],
                "detail": "Predicat de primalite applique uniquement a des constantes litterales (temoin fixe, ex. Prime 3).",
            })
        if not has_set_inf and has_univ and has_exist:
            if not has_lower_bound_on_existential(core_conclusion, all_univ_vars):
                findings.append({
                    "code": "TWIN_PRIMES_UNBOUNDED_MISSING",
                    "severity": "error",
                    "line": main_thm["line"],
                    "detail": "Borne inferieure (p ≥ N / N ≤ p / p > N / N < p) absente : l'enonce ne garantit pas l'infinite des paires.",
                })

    return main_thm["name"]


# --- Semantic Warnings ---

def extract_hypothesis_exprs(thm: dict[str, Any]) -> list[list[Token]]:
    hyps: list[list[Token]] = []
    for g in extract_binder_groups_from_tokens(thm["binders_tokens"]):
        if g["kind"] in ("[", "bare"):
            continue
        c_idx = find_top_level_colon_tokens(g["tokens"])
        if c_idx != -1:
            hyps.append(strip_outer_parens_tokens(g["tokens"][c_idx + 1 :]))

    cursor = strip_outer_parens_tokens(thm["type_tokens"])
    safety = 0
    while cursor and safety < 32:
        safety += 1
        cursor = strip_outer_parens_tokens(cursor)
        f_split = split_outer_forall_tokens(cursor)
        if f_split is not None:
            b_toks, body_toks = f_split
            has_br = any(t.kind == "SYMBOL" and t.value in ("(", "{", "[", "{{", "⦃") for t in b_toks)
            if has_br:
                for g in extract_binder_groups_from_tokens(b_toks):
                    c_idx = find_top_level_colon_tokens(g["tokens"])
                    if c_idx != -1:
                        hyps.append(strip_outer_parens_tokens(g["tokens"][c_idx + 1 :]))
            else:
                c_idx = find_top_level_colon_tokens(b_toks)
                if c_idx != -1:
                    hyps.append(strip_outer_parens_tokens(b_toks[c_idx + 1 :]))
            cursor = body_toks
            continue
        a_split = split_first_top_level_arrow_tokens(cursor)
        if a_split is not None:
            hyps.append(strip_outer_parens_tokens(a_split[0]))
            cursor = a_split[1]
            continue
        break
    return hyps


def is_vacuous_single_hyp(toks: list[Token]) -> str | None:
    cur = strip_outer_parens_tokens(toks)
    if not cur:
        return None
    if len(cur) == 1 and cur[0].kind == "IDENT" and cur[0].value in ("False", "Empty", "PEmpty"):
        return f"Hypothese vide/absurde ({cur[0].value})"
    if (
        len(cur) == 2
        and ((cur[0].kind == "SYMBOL" and cur[0].value == "¬") or (cur[0].kind == "IDENT" and cur[0].value == "Not"))
        and cur[1].kind == "IDENT"
        and cur[1].value == "True"
    ):
        return "Hypothese absurde (¬ True)"
    if len(cur) == 3 and cur[1].kind == "SYMBOL":
        op = cur[1].value
        l_tok, r_tok = cur[0], cur[2]
        if op == "=":
            if (l_tok.value == "True" and r_tok.value == "False") or (l_tok.value == "False" and r_tok.value == "True"):
                return f"Hypothese absurde ({l_tok.value} = {r_tok.value})"
            if (
                l_tok.kind == "NUMBER"
                and r_tok.kind == "NUMBER"
                and re.fullmatch(r"\d+", l_tok.value)
                and re.fullmatch(r"\d+", r_tok.value)
                and int(l_tok.value) != int(r_tok.value)
            ):
                return f"Hypothese numerique absurde ({l_tok.value} = {r_tok.value})"
        if op in ("≠", "!=", "<", ">") and l_tok.value == r_tok.value:
            return f"Hypothese irreflexive absurde ({l_tok.value} {op} {r_tok.value})"
    return None


def has_contradictory_hyp_pair(hyps: list[list[Token]]) -> str | None:
    texts = [tokens_to_canonical_text(h) for h in hyps]
    text_set = set(texts)
    for h, txt in zip(hyps, texts):
        if len(h) >= 2 and ((h[0].kind == "SYMBOL" and h[0].value == "¬") or (h[0].kind == "IDENT" and h[0].value == "Not")):
            inner = tokens_to_canonical_text(strip_outer_parens_tokens(h[1:]))
            if inner and inner in text_set:
                return f"Hypotheses contradictoires ({inner} et ¬ {inner})"
        if len(h) == 3 and h[1].kind == "SYMBOL":
            a, op, b = h[0].value, h[1].value, h[2].value
            if op == "=":
                for neq in (f"{a} ≠ {b}", f"{a} != {b}", f"{b} ≠ {a}", f"{b} != {a}"):
                    if neq in text_set:
                        return f"Hypotheses contradictoires ({txt} et {a} ≠ {b})"
                if b == "0":
                    for pos in (f"{a} ≥ 1", f"{a} >= 1", f"1 ≤ {a}", f"1 <= {a}", f"0 < {a}", f"{a} > 0"):
                        if pos in text_set:
                            return f"Hypotheses contradictoires ({txt} et {pos})"
            elif op == "<":
                for opp in (f"{b} < {a}", f"{b} ≤ {a}", f"{b} <= {a}", f"{a} > {b}", f"{a} ≥ {b}", f"{a} >= {b}"):
                    if opp in text_set:
                        return f"Hypotheses contradictoires ({txt} et {opp})"
    return None


def has_nonzero_guard_in_signature(sig: list[Token]) -> bool:
    n = len(sig)
    for i, t in enumerate(sig):
        if t.kind == "SYMBOL" and t.value in ("≠", "!="):
            if (i + 1 < n and sig[i + 1].value == "0") or (i > 0 and sig[i - 1].value == "0"):
                return True
        if t.kind == "SYMBOL" and t.value in ("<", "≤", "<="):
            if i > 0 and sig[i - 1].value in ("0", "1", "2"):
                return True
        if t.kind == "SYMBOL" and t.value in (">", "≥", ">="):
            if i + 1 < n and sig[i + 1].value in ("0", "1", "2"):
                return True
    return False


def scan_semantic_warnings(
    theorems: list[dict[str, Any]],
    defs_list: list[dict[str, Any]],
    findings: list[dict[str, Any]],
) -> None:
    sinf_names = {"sInf", "sSup", "iInf", "iSup", "csInf", "csSup"}
    non_nat_casts = {"ℤ", "ℚ", "ℝ", "ℂ", "Int", "Rat", "Real", "Complex", "Polynomial", "PowerSeries"}

    for thm in theorems:
        sig = thm["binders_tokens"] + thm["type_tokens"]
        has_nat = any(t.kind == "IDENT" and t.value in ("Nat", "ℕ") for t in sig)

        # 1. Nat.sub / truncating Nat subtraction
        flagged_sub = False
        for i, t in enumerate(sig):
            if flagged_sub:
                break
            if t.kind == "IDENT" and t.value == "Nat" and i + 2 < len(sig) and sig[i + 1].value == "." and sig[i + 2].value == "sub":
                findings.append({
                    "code": "SEMANTIC_NAT_SUB",
                    "severity": "warning",
                    "line": t.line,
                    "detail": f"Soustraction tronquee Nat.sub dans la signature de {thm['name']}.",
                })
                flagged_sub = True
            elif has_nat and t.kind == "SYMBOL" and t.value == "-":
                prev = sig[i - 1] if i > 0 else None
                is_binary = prev is not None and (prev.kind in ("IDENT", "NUMBER") or prev.value in (")", "]", "⟩"))
                if is_binary:
                    window = sig[max(0, i - 6) : min(len(sig), i + 7)]
                    if not any(w.kind == "IDENT" and w.value in non_nat_casts for w in window):
                        findings.append({
                            "code": "SEMANTIC_NAT_SUB",
                            "severity": "warning",
                            "line": t.line,
                            "detail": f"Soustraction sur Nat potentiellement tronquee dans la signature de {thm['name']}.",
                        })
                        flagged_sub = True

        # 2. Division by zero
        has_guard = has_nonzero_guard_in_signature(sig)
        flagged_div = False
        for i, t in enumerate(sig):
            if flagged_div:
                break
            if t.kind == "SYMBOL" and t.value == "/":
                nxt = sig[i + 1] if i + 1 < len(sig) else None
                if nxt and nxt.kind == "NUMBER" and nxt.value == "0":
                    findings.append({
                        "code": "SEMANTIC_DIV_BY_ZERO",
                        "severity": "warning",
                        "line": t.line,
                        "detail": f"Division litterale par 0 dans la signature de {thm['name']} (x / 0 = 0 en Lean).",
                    })
                    flagged_div = True
                else:
                    is_pos_lit = bool(nxt and nxt.kind == "NUMBER" and re.fullmatch(r"\d+", nxt.value) and int(nxt.value) > 0)
                    if not is_pos_lit and not has_guard:
                        findings.append({
                            "code": "SEMANTIC_DIV_BY_ZERO",
                            "severity": "warning",
                            "line": t.line,
                            "detail": f"Division potentiellement non gardee contre 0 dans la signature de {thm['name']}.",
                        })
                        flagged_div = True
            elif (
                t.kind == "IDENT"
                and t.value in ("Div", "HDiv")
                and i + 2 < len(sig)
                and sig[i + 1].value == "."
                and sig[i + 2].value in ("div", "hDiv")
            ):
                if not has_guard:
                    findings.append({
                        "code": "SEMANTIC_DIV_BY_ZERO",
                        "severity": "warning",
                        "line": t.line,
                        "detail": f"Operateur {t.value}.{sig[i + 2].value} sans garde de non-nullite apparente dans {thm['name']}.",
                    })
                    flagged_div = True

        # 3. tsum / ∑'
        for t in sig:
            if (t.kind == "SYMBOL" and t.value == "∑'") or (t.kind == "IDENT" and t.value == "tsum"):
                findings.append({
                    "code": "SEMANTIC_TSUM",
                    "severity": "warning",
                    "line": t.line,
                    "detail": f"Somme infinie tsum/∑' dans la signature de {thm['name']} (vaut 0 si non sommable).",
                })
                break

        # 4. sInf / sSup / iInf / iSup
        for t in sig:
            if (t.kind == "IDENT" and t.value in sinf_names) or (t.kind == "SYMBOL" and t.value in ("⨅", "⨆")):
                findings.append({
                    "code": "SEMANTIC_SINF_SSUP",
                    "severity": "warning",
                    "line": t.line,
                    "detail": f"Operateur borne {t.value} dans la signature de {thm['name']} (valeur par defaut 0 sur ensemble vide/non borne).",
                })
                break

        # 5. Vacuous or contradictory hypotheses
        hyps = extract_hypothesis_exprs(thm)
        flagged_vac = False
        for h in hyps:
            reason = is_vacuous_single_hyp(h)
            if reason:
                findings.append({
                    "code": "SEMANTIC_VACUOUS_HYPOTHESIS",
                    "severity": "warning",
                    "line": thm["line"],
                    "detail": f"{reason} dans la signature de {thm['name']}.",
                })
                flagged_vac = True
                break
        if not flagged_vac:
            pair_reason = has_contradictory_hyp_pair(hyps)
            if pair_reason:
                findings.append({
                    "code": "SEMANTIC_VACUOUS_HYPOTHESIS",
                    "severity": "warning",
                    "line": thm["line"],
                    "detail": f"{pair_reason} dans la signature de {thm['name']}.",
                })

    for d in defs_list:
        if has_degenerate_div_by_zero(d["body_tokens"]):
            findings.append({
                "code": "SEMANTIC_DIV_BY_ZERO",
                "severity": "warning",
                "line": d["line"],
                "detail": f"Division par 0 ou (x - x) dans la definition {d['name']}.",
            })
        for t in d["body_tokens"]:
            if (t.kind == "SYMBOL" and t.value == "∑'") or (t.kind == "IDENT" and t.value == "tsum"):
                findings.append({
                    "code": "SEMANTIC_TSUM",
                    "severity": "warning",
                    "line": t.line,
                    "detail": f"Somme infinie tsum/∑' dans la definition {d['name']} (vaut 0 si non sommable).",
                })
                break
        for t in d["body_tokens"]:
            if (
                t.kind == "IDENT"
                and (t.value in sinf_names or bool(re.match(r"^(?:sInf|sSup|iInf|iSup|csInf|csSup)", t.value)))
            ) or (t.kind == "SYMBOL" and t.value in ("⨅", "⨆")):
                findings.append({
                    "code": "SEMANTIC_SINF_SSUP",
                    "severity": "warning",
                    "line": t.line,
                    "detail": f"Operateur borne {t.value} dans la definition {d['name']} (valeur par defaut 0 sur ensemble vide/non borne).",
                })
                break


# --- Finalization & Public API ---

def finalize_findings(raw_findings: list[dict[str, Any]]) -> list[dict[str, Any]]:
    seen: set[tuple[str, str, int]] = set()
    dedup: list[dict[str, Any]] = []
    for f in raw_findings:
        key = (f["code"], f["severity"], int(f["line"]))
        if key in seen:
            continue
        seen.add(key)
        dedup.append({
            "code": f["code"],
            "severity": f["severity"],
            "line": int(f["line"]),
            "detail": f["detail"],
        })
    dedup.sort(key=lambda x: (x["line"], 0 if x["severity"] == "error" else 1, x["code"]))
    return dedup


def audit_lean_source(
    *, source: str | None, toolchain: str | None, conjecture: str = "generic"
) -> dict[str, Any]:
    findings: list[dict[str, Any]] = []

    if conjecture not in VALID_CONJECTURES:
        findings.append({
            "code": "UNSUPPORTED_CONJECTURE",
            "severity": "error",
            "line": 1,
            "detail": f"Conjecture non supportee : {conjecture}. Valeurs attendues : collatz, twin_primes, generic.",
        })
        return {
            "schema": SCHEMA_VERSION,
            "ok": False,
            "conjecture": str(conjecture),
            "toolchain": None,
            "mainTheorem": None,
            "findings": finalize_findings(findings),
        }

    _, tc_version, tc_findings = check_toolchain(toolchain)
    findings.extend(tc_findings)

    if not isinstance(source, str) or source.strip() == "":
        findings.append({
            "code": "EMPTY_SOURCE",
            "severity": "error",
            "line": 1,
            "detail": "Source Lean vide ou non textuelle.",
        })
        return {
            "schema": SCHEMA_VERSION,
            "ok": False,
            "conjecture": conjecture,
            "toolchain": tc_version,
            "mainTheorem": None,
            "findings": finalize_findings(findings),
        }

    normalized = normalize_source(source)
    scan_raw_unicode(normalized, findings)
    tokens = tokenize_lean(normalized, findings)

    if not tokens:
        findings.append({
            "code": "EMPTY_SOURCE",
            "severity": "error",
            "line": 1,
            "detail": "Source Lean sans aucun jeton de code (uniquement commentaires ou espaces).",
        })
        return {
            "schema": SCHEMA_VERSION,
            "ok": False,
            "conjecture": conjecture,
            "toolchain": tc_version,
            "mainTheorem": None,
            "findings": finalize_findings(findings),
        }

    deferred_local_instances, has_mathlib_import = scan_bypasses_and_structure(tokens, conjecture, findings)
    theorems, defs_map, defs_by_short, defs_list = extract_declarations(tokens)
    validate_pure_init_nat_prime_defs(defs_list, has_mathlib_import, findings)
    check_deferred_local_instances(deferred_local_instances, defs_map, conjecture, findings)
    check_theorem_binder_shadowing(theorems, findings)
    main_theorem = check_statement_fidelity(theorems, defs_map, defs_by_short, conjecture, findings)
    scan_semantic_warnings(theorems, defs_list, findings)

    final_findings = finalize_findings(findings)
    return {
        "schema": SCHEMA_VERSION,
        "ok": all(f["severity"] != "error" for f in final_findings),
        "conjecture": conjecture,
        "toolchain": tc_version,
        "mainTheorem": main_theorem,
        "findings": final_findings,
    }


# --- CLI Entrypoint ---

def find_toolchain_upwards(start_dir: Path) -> str:
    cur = start_dir.resolve()
    while True:
        candidate = cur / "lean-toolchain"
        if candidate.is_file():
            return candidate.read_text(encoding="utf-8")
        parent = cur.parent
        if parent == cur:
            break
        cur = parent
    return ""


def resolve_toolchain_arg(toolchain_arg: str | None, abs_file: Path) -> str:
    if toolchain_arg is None:
        return find_toolchain_upwards(abs_file.parent)
    trimmed = toolchain_arg.strip()
    if trimmed == "":
        return ""
    if trimmed.startswith("leanprover/") or re.match(r"^v?\d+\.\d+\.\d+", trimmed):
        return trimmed
    candidate = Path(trimmed).resolve()
    if candidate.is_file():
        return candidate.read_text(encoding="utf-8")
    return trimmed


def parse_cli_args(argv: list[str]) -> dict[str, Any]:
    file_path: str | None = None
    toolchain: str | None = None
    conjecture = "generic"
    json_flag = False
    positional: list[str] = []

    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg in ("--file", "-f"):
            if i + 1 >= len(argv):
                return {"error": "Argument manquant apres --file."}
            file_path = argv[i + 1]
            i += 2
        elif arg in ("--toolchain", "-t"):
            if i + 1 >= len(argv):
                return {"error": "Argument manquant apres --toolchain."}
            toolchain = argv[i + 1]
            i += 2
        elif arg in ("--conjecture", "-c"):
            if i + 1 >= len(argv):
                return {"error": "Argument manquant apres --conjecture."}
            conjecture = argv[i + 1]
            i += 2
        elif arg == "--json":
            json_flag = True
            i += 1
        elif arg.startswith("-"):
            return {"error": f"Option CLI inconnue : {arg}."}
        else:
            positional.append(arg)
            i += 1

    if file_path is None and len(positional) == 1:
        file_path = positional[0]
    elif positional and file_path is not None:
        return {"error": "Arguments positionnels en trop avec --file."}
    elif len(positional) > 1:
        return {"error": "Un seul fichier .lean attendu."}

    if not file_path:
        return {"error": "Fichier requis (--file <path.lean>)."}
    if conjecture not in VALID_CONJECTURES:
        return {"error": f"Conjecture invalide : {conjecture} (attendu : collatz, twin_primes, generic)."}

    return {"file": file_path, "toolchain": toolchain, "conjecture": conjecture, "json_flag": json_flag}


def main(argv: list[str] | None = None) -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    if hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(encoding="utf-8")

    parsed = parse_cli_args(sys.argv[1:] if argv is None else argv)
    if "error" in parsed:
        err_obj = {
            "schema": SCHEMA_VERSION,
            "ok": False,
            "conjecture": "generic",
            "toolchain": None,
            "mainTheorem": None,
            "findings": [{"code": "CLI_INVALID_ARGS", "severity": "error", "line": 1, "detail": parsed["error"]}],
        }
        print(json.dumps(err_obj, ensure_ascii=False))
        print(f"Error: {parsed['error']}", file=sys.stderr)
        return 2

    abs_file = Path(parsed["file"]).resolve()
    if not abs_file.is_file():
        msg = f"Fichier Lean introuvable : {parsed['file']}."
        err_obj = {
            "schema": SCHEMA_VERSION,
            "ok": False,
            "conjecture": parsed["conjecture"],
            "toolchain": None,
            "mainTheorem": None,
            "findings": [{"code": "LEAN_FILE_NOT_FOUND", "severity": "error", "line": 1, "detail": msg}],
        }
        print(json.dumps(err_obj, ensure_ascii=False))
        print(f"Error: {msg}", file=sys.stderr)
        return 2

    try:
        source = abs_file.read_text(encoding="utf-8")
    except OSError as exc:
        msg = f"Impossible de lire {parsed['file']} : {exc}"
        err_obj = {
            "schema": SCHEMA_VERSION,
            "ok": False,
            "conjecture": parsed["conjecture"],
            "toolchain": None,
            "mainTheorem": None,
            "findings": [{"code": "LEAN_FILE_READ_ERROR", "severity": "error", "line": 1, "detail": msg}],
        }
        print(json.dumps(err_obj, ensure_ascii=False))
        print(f"Error: {msg}", file=sys.stderr)
        return 2

    tc_str = resolve_toolchain_arg(parsed["toolchain"], abs_file)
    report = audit_lean_source(
        source=source,
        toolchain=tc_str,
        conjecture=parsed["conjecture"],
    )
    print(json.dumps(report, ensure_ascii=False))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
