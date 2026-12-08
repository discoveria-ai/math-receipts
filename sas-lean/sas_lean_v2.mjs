#!/usr/bin/env node
/**
 * sas_lean_v2.mjs — Lean 4 Static Audit & Statement Fidelity Engine (verify-lean-sas/2)
 * Zero external dependencies (Node ESM stdlib only).
 * Implements SPEC-SAS-V2.md deterministically for 100% parity with src/sas_lean_v2.py.
 */

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

export const SCHEMA_VERSION = "verify-lean-sas/2";
const MIN_LEAN_VERSION = { major: 4, minor: 20, patch: 0 };
const VULNERABLE_VERSIONS = new Map([
  [
    "4.32.1",
    {
      code: "TOOLCHAIN_VULNERABLE_4_32_1",
      detail:
        "Version Lean 4.32.1 exposee au defaut noyau #14576 (sonde A02-C2) ; version >= 4.32.2 requise.",
    },
  ],
]);

const VALID_CONJECTURES = new Set(["collatz", "twin_primes", "generic"]);

// --- Unicode Security Tables (exact numeric code points for Node/Python parity) ---

const BIDI_CONTROL_CPS = new Set([
  0x061c, // ARABIC LETTER MARK
  0x200e, // LRM
  0x200f, // RLM
  0x202a, // LRE
  0x202b, // RLE
  0x202c, // PDF
  0x202d, // LRO
  0x202e, // RLO
  0x2066, // LRI
  0x2067, // RLI
  0x2068, // FSI
  0x2069, // PDI
]);

const INVISIBLE_CPS = new Set([
  0x00ad, // SOFT HYPHEN
  0x034f, // COMBINING GRAPHEME JOINER
  0x115f, // HANGUL CHOSEONG FILLER
  0x1160, // HANGUL JUNGSEONG FILLER
  0x180e, // MONGOLIAN VOWEL SEPARATOR
  0x200b, // ZWSP
  0x200c, // ZWNJ
  0x200d, // ZWJ
  0x2060, // WORD JOINER
  0x2061, // FUNCTION APPLICATION
  0x2062, // INVISIBLE TIMES
  0x2063, // INVISIBLE SEPARATOR
  0x2064, // INVISIBLE PLUS
  0x2800, // BRAILLE PATTERN BLANK
  0x3164, // HANGUL FILLER
  0xfeff, // BOM / ZWNBSP (when offset > 0)
  0xffa0, // HALFWIDTH HANGUL FILLER
]);

// Greek letters visually indistinguishable from Latin + lunate sigma / yot / etc.
const GREEK_STRICT_CONFUSABLES = new Set([
  0x0391, // Α (A)
  0x0392, // Β (B)
  0x0395, // Ε (E)
  0x0396, // Ζ (Z)
  0x0397, // Η (H)
  0x0399, // Ι (I)
  0x039a, // Κ (K)
  0x039c, // Μ (M)
  0x039d, // Ν (N)
  0x039f, // Ο (O)
  0x03a1, // Ρ (P)
  0x03a4, // Τ (T)
  0x03a5, // Υ (Y)
  0x03a7, // Χ (X)
  0x03bf, // ο (o)
  0x03d2, // ϒ
  0x03dc, // Ϝ
  0x03f2, // ϲ (c)
  0x03f3, // ϳ (j)
  0x03f9, // Ϲ (C)
  0x03fa, // Ϻ (M)
]);

const IPA_STRICT_CONFUSABLES = new Set([
  0x0131, // ı dotless i
  0x0237, // ȷ dotless j
]);

const MATHLIB_SINGLETON_ALLOWLIST = new Set([
  "ℕ", "ℤ", "ℚ", "ℝ", "ℂ", "ℙ", "𝔽", "ℍ", "𝔼", "𝕜", "𝓝",
]);

const SKELETON_MAP = new Map([
  // Cyrillic -> Latin
  ["А", "A"], ["В", "B"], ["С", "C"], ["Е", "E"], ["Н", "H"], ["І", "I"],
  ["Ј", "J"], ["К", "K"], ["М", "M"], ["О", "O"], ["Р", "P"], ["Ѕ", "S"],
  ["Т", "T"], ["Х", "X"], ["Ү", "Y"], ["а", "a"], ["с", "c"], ["ԁ", "d"],
  ["е", "e"], ["ɡ", "g"], ["һ", "h"], ["і", "i"], ["ј", "j"], ["к", "k"],
  ["м", "m"], ["о", "o"], ["р", "p"], ["ѕ", "s"], ["т", "t"], ["у", "y"],
  ["х", "x"], ["ѵ", "v"], ["г", "r"], ["п", "n"], ["и", "u"], ["в", "b"],
  // Greek -> Latin (both strict and math letters for keyword collision checks)
  ["Α", "A"], ["Β", "B"], ["Ε", "E"], ["Ζ", "Z"], ["Η", "H"], ["Ι", "I"],
  ["Κ", "K"], ["Μ", "M"], ["Ν", "N"], ["Ο", "O"], ["Ρ", "P"], ["Τ", "T"],
  ["Υ", "Y"], ["Χ", "X"], ["Ϲ", "C"], ["Ϻ", "M"],
  ["α", "a"], ["β", "b"], ["ε", "e"], ["ι", "i"], ["κ", "k"], ["ν", "v"],
  ["ο", "o"], ["ρ", "p"], ["τ", "t"], ["υ", "u"], ["χ", "x"], ["ϲ", "c"],
  ["ϳ", "j"], ["ω", "w"], ["η", "n"], ["γ", "y"],
  // IPA / Latin lookalikes
  ["ı", "i"], ["ȷ", "j"], ["ℓ", "l"],
]);

const SENSITIVE_SKELETONS = new Set([
  "sorry", "sorryax", "admit", "axiom", "constant", "opaque", "unsafe",
  "unsafecast", "partial", "theorem", "lemma", "def", "abbrev", "example",
  "forall", "exists", "false", "true", "prop", "nat", "int", "rat", "real",
  "pnat", "prime", "collatz", "decidable", "decidableeq", "implemented_by",
  "extern", "csimp", "export", "native_decide", "ofreducebool", "ofreducenat",
  "trustcompiler", "mathlib", "init", "std", "lean", "macro", "macro_rules",
  "elab", "elab_rules", "syntax", "notation", "set_option", "variable",
  "include", "open", "namespace", "run_cmd", "initialize", "builtin_initialize",
]);

function isIdentStart(cp) {
  if ((cp >= 0x41 && cp <= 0x5a) || (cp >= 0x61 && cp <= 0x7a) || cp === 0x5f) return true;
  if (cp >= 0xc0 && cp <= 0x024f && cp !== 0xd7 && cp !== 0xf7) return true;
  if (cp >= 0x0250 && cp <= 0x02ff) return true;
  if (cp >= 0x0370 && cp <= 0x03ff && cp !== 0x037e && cp !== 0x0387) return true;
  if (cp >= 0x0400 && cp <= 0x052f) return true;
  if (cp >= 0x2de0 && cp <= 0x2dff) return true;
  if (cp >= 0xa640 && cp <= 0xa69f) return true;
  if (cp >= 0x0531 && cp <= 0x0587) return true;
  if (cp >= 0x13a0 && cp <= 0x13ff) return true;
  if (cp >= 0x1f00 && cp <= 0x1fff) return true;
  if (
    cp === 0x2102 ||
    cp === 0x2107 ||
    (cp >= 0x210a && cp <= 0x2113) ||
    cp === 0x2115 ||
    (cp >= 0x2119 && cp <= 0x211d) ||
    cp === 0x2124 ||
    cp === 0x2128 ||
    cp === 0x212c ||
    cp === 0x212d ||
    (cp >= 0x212f && cp <= 0x2139) ||
    (cp >= 0x213c && cp <= 0x213f) ||
    (cp >= 0x2145 && cp <= 0x2149)
  ) {
    return true;
  }
  if (cp >= 0x1d400 && cp <= 0x1d7ff) return true;
  if ((cp >= 0xff21 && cp <= 0xff3a) || (cp >= 0xff41 && cp <= 0xff5a)) return true;
  return false;
}

function isIdentPart(cp) {
  if (isIdentStart(cp)) return true;
  if (cp >= 0x30 && cp <= 0x39) return true;
  if (cp === 0x27) return true; // prime '
  if (cp === 0x00b2 || cp === 0x00b3 || cp === 0x00b9) return true;
  if (cp >= 0x1d2c && cp <= 0x1d6a) return true;
  if (cp >= 0x2070 && cp <= 0x209f) return true;
  return false;
}

function isAsciiDigit(cp) {
  return cp >= 0x30 && cp <= 0x39;
}

function isHexDigit(cp) {
  return (
    (cp >= 0x30 && cp <= 0x39) ||
    (cp >= 0x41 && cp <= 0x46) ||
    (cp >= 0x61 && cp <= 0x66)
  );
}

function isAsciiIdentStart(cp) {
  return (cp >= 0x41 && cp <= 0x5a) || (cp >= 0x61 && cp <= 0x7a) || cp === 0x5f;
}

function isAsciiIdentPart(cp) {
  return isAsciiIdentStart(cp) || isAsciiDigit(cp) || cp === 0x27;
}

function isCyrillic(cp) {
  return (
    (cp >= 0x0400 && cp <= 0x052f) ||
    (cp >= 0x2de0 && cp <= 0x2dff) ||
    (cp >= 0xa640 && cp <= 0xa69f)
  );
}

function isArmenianOrCherokeeOrFullwidth(cp) {
  return (
    (cp >= 0x0531 && cp <= 0x0587) ||
    (cp >= 0x13a0 && cp <= 0x13ff) ||
    (cp >= 0xff21 && cp <= 0xff3a) ||
    (cp >= 0xff41 && cp <= 0xff5a)
  );
}

function toConfusableSkeleton(str) {
  let out = "";
  for (const ch of str) {
    const cp = ch.codePointAt(0);
    if (cp >= 0xff21 && cp <= 0xff3a) {
      out += String.fromCodePoint(cp - 0xff21 + 0x41);
    } else if (cp >= 0xff41 && cp <= 0xff5a) {
      out += String.fromCodePoint(cp - 0xff41 + 0x61);
    } else if (cp >= 0x1d400 && cp <= 0x1d7ff) {
      // Mathematical alphanumeric rough mapping to Latin via NFKD
      const norm = ch.normalize("NFKD");
      out += norm;
    } else if (SKELETON_MAP.has(ch)) {
      out += SKELETON_MAP.get(ch);
    } else {
      out += ch;
    }
  }
  return out;
}

function isPureAscii(str) {
  for (let i = 0; i < str.length; i += 1) {
    if (str.charCodeAt(i) > 0x7f) return false;
  }
  return true;
}

function checkIdentHomoglyph(name) {
  if (!name || isPureAscii(name)) return null;
  if (MATHLIB_SINGLETON_ALLOWLIST.has(name)) return null;

  for (const ch of name) {
    const cp = ch.codePointAt(0);
    if (isCyrillic(cp)) {
      return `Caractere cyrillique U+${cp.toString(16).toUpperCase().padStart(4, "0")} dans l'identifiant '${name}'.`;
    }
    if (GREEK_STRICT_CONFUSABLES.has(cp)) {
      return `Homoglyphe grec confusable U+${cp.toString(16).toUpperCase().padStart(4, "0")} dans l'identifiant '${name}'.`;
    }
    if (IPA_STRICT_CONFUSABLES.has(cp) || isArmenianOrCherokeeOrFullwidth(cp)) {
      return `Homoglyphe Unicode U+${cp.toString(16).toUpperCase().padStart(4, "0")} dans l'identifiant '${name}'.`;
    }
    if (cp >= 0x1d400 && cp <= 0x1d7ff) {
      return `Symbole mathematique alphanumerique U+${cp.toString(16).toUpperCase().padStart(4, "0")} dans l'identifiant '${name}'.`;
    }
  }

  // Check if non-ASCII identifier collides with a sensitive Lean keyword / math symbol
  const skel = toConfusableSkeleton(name);
  if (isPureAscii(skel) && SENSITIVE_SKELETONS.has(skel.toLowerCase())) {
    return `Identifiant non-ASCII '${name}' dont le squelette '${skel}' usurpe un mot-cle ou symbole sensible.`;
  }
  // Check Greek nu ('ν') mapped alternatively to 'n' for collisions like 'νat' / 'νative_decide'
  if (name.includes("ν")) {
    const skelN = toConfusableSkeleton(name.replace(/ν/g, "n"));
    if (isPureAscii(skelN) && SENSITIVE_SKELETONS.has(skelN.toLowerCase())) {
      return `Identifiant non-ASCII '${name}' dont le squelette '${skelN}' usurpe un mot-cle ou symbole sensible.`;
    }
  }
  return null;
}

// --- Pre-lex Raw Unicode Security Scan ---

function normalizeSource(raw) {
  let s = raw.replace(/\r\n/g, "\n").replace(/\r/g, "\n");
  if (s.length > 0 && s.charCodeAt(0) === 0xfeff) {
    s = s.slice(1);
  }
  return s;
}

function scanRawUnicode(source, findings) {
  let line = 1;
  for (let i = 0; i < source.length; ) {
    const cp = source.codePointAt(i);
    const step = cp > 0xffff ? 2 : 1;
    if (cp === 0x0a) {
      line += 1;
    } else if (cp === 0x0000) {
      findings.push({
        code: "NULL_BYTE_DETECTED",
        severity: "error",
        line,
        detail: "Octet nul U+0000 detecte dans la source.",
      });
    } else if (BIDI_CONTROL_CPS.has(cp)) {
      findings.push({
        code: "UNICODE_BIDI_CONTROL",
        severity: "error",
        line,
        detail: `Caractere de controle BiDi U+${cp.toString(16).toUpperCase().padStart(4, "0")} detecte (risque Trojan Source).`,
      });
    } else if (INVISIBLE_CPS.has(cp)) {
      findings.push({
        code: "UNICODE_INVISIBLE_CHAR",
        severity: "error",
        line,
        detail: `Caractere Unicode invisible/largeur nulle U+${cp.toString(16).toUpperCase().padStart(4, "0")} detecte.`,
      });
    }
    i += step;
  }
}

// --- Lean 4 Tokenizer ---

const MULTI_CHAR_SYMBOLS = [
  "...", "<->", ":=", "->", "=>", "<=", ">=", "!=", "/\\", "\\/", "@[", "{{", "}}",
  "∑'", "::", "..", "|>", "<|", "^[", "&&", "||", "==", "++",
];

function matchCharLitLength(src, start) {
  // src[start] === "'"
  const n = src.length;
  if (start + 2 >= n) return -1;
  const c1 = src[start + 1];
  if (c1 === "'" || c1 === "\n" || c1 === "\r") return -1;
  if (c1 === "\\") {
    if (start + 3 >= n) return -1;
    const esc = src[start + 2];
    if ("nrt\\\"'0".includes(esc)) {
      if (src[start + 3] === "'") return 4;
      return -1;
    }
    if (esc === "x") {
      if (
        start + 5 < n &&
        isHexDigit(src.charCodeAt(start + 3)) &&
        isHexDigit(src.charCodeAt(start + 4)) &&
        src[start + 5] === "'"
      ) {
        return 6;
      }
      return -1;
    }
    if (esc === "u") {
      if (
        start + 7 < n &&
        isHexDigit(src.charCodeAt(start + 3)) &&
        isHexDigit(src.charCodeAt(start + 4)) &&
        isHexDigit(src.charCodeAt(start + 5)) &&
        isHexDigit(src.charCodeAt(start + 6)) &&
        src[start + 7] === "'"
      ) {
        return 8;
      }
      return -1;
    }
    return -1;
  }
  const cp = src.codePointAt(start + 1);
  const step = cp > 0xffff ? 2 : 1;
  if (start + 1 + step < n && src[start + 1 + step] === "'") {
    return 2 + step;
  }
  return -1;
}

export function tokenizeLean(source, findings) {
  const tokens = [];
  const n = source.length;
  let i = 0;
  let line = 1;
  let hadSpace = true;

  // Stack of active interpolated strings: each frame tracks brace nesting depth inside `{...}`
  const interpStack = [];

  function lexInterpolatedTail(startLine) {
    // Continue scanning an interpolated string body until unescaped `"` or `{`
    while (i < n) {
      const ch = source[i];
      if (ch === "\n") {
        line += 1;
        i += 1;
        continue;
      }
      if (ch === "\\") {
        if (i + 1 < n) {
          if (source[i + 1] === "\n") line += 1;
          i += 2;
        } else {
          i += 1;
        }
        continue;
      }
      if (ch === "{") {
        i += 1;
        interpStack.push({ braceDepth: 1, startLine });
        tokens.push({
          kind: "SYMBOL",
          text: "{",
          value: "{",
          line,
          escaped: false,
          spaceBefore: true,
        });
        hadSpace = true;
        return;
      }
      if (ch === '"') {
        i += 1;
        tokens.push({
          kind: "STRING",
          text: '""',
          value: "",
          line: startLine,
          escaped: false,
          spaceBefore: hadSpace,
        });
        hadSpace = false;
        return;
      }
      const cp = source.codePointAt(i);
      i += cp > 0xffff ? 2 : 1;
    }
    findings.push({
      code: "LEXER_UNCLOSED_STRING",
      severity: "error",
      line: startLine,
      detail: "Chaine interpolee non fermee avant la fin du fichier.",
    });
  }

  while (i < n) {
    const ch = source[i];

    // Whitespace
    if (ch === " " || ch === "\t" || ch === "\f" || ch === "\v") {
      hadSpace = true;
      i += 1;
      continue;
    }
    if (ch === "\n") {
      line += 1;
      hadSpace = true;
      i += 1;
      continue;
    }

    // Line comment `--`
    if (ch === "-" && i + 1 < n && source[i + 1] === "-") {
      hadSpace = true;
      i += 2;
      while (i < n && source[i] !== "\n") {
        i += 1;
      }
      continue;
    }

    // Nested block comment `/- ... -/` (including `/--` and `/-!`)
    if (ch === "/" && i + 1 < n && source[i + 1] === "-") {
      const startLine = line;
      hadSpace = true;
      let depth = 1;
      i += 2;
      while (i < n && depth > 0) {
        if (source[i] === "\n") {
          line += 1;
          i += 1;
        } else if (source[i] === "/" && i + 1 < n && source[i + 1] === "-") {
          depth += 1;
          i += 2;
        } else if (source[i] === "-" && i + 1 < n && source[i + 1] === "/") {
          depth -= 1;
          i += 2;
        } else {
          i += 1;
        }
      }
      if (depth > 0) {
        findings.push({
          code: "LEXER_UNCLOSED_COMMENT",
          severity: "error",
          line: startLine,
          detail: "Commentaire de bloc /- non ferme avant la fin du fichier.",
        });
      }
      continue;
    }

    // If inside an interpolated string's `{...}`, track `{` and `}` to resume string on closing `}`
    if (interpStack.length > 0) {
      if (ch === "{") {
        interpStack[interpStack.length - 1].braceDepth += 1;
        tokens.push({
          kind: "SYMBOL",
          text: "{",
          value: "{",
          line,
          escaped: false,
          spaceBefore: hadSpace,
        });
        hadSpace = false;
        i += 1;
        continue;
      }
      if (ch === "}") {
        const top = interpStack[interpStack.length - 1];
        top.braceDepth -= 1;
        tokens.push({
          kind: "SYMBOL",
          text: "}",
          value: "}",
          line,
          escaped: false,
          spaceBefore: hadSpace,
        });
        hadSpace = false;
        i += 1;
        if (top.braceDepth === 0) {
          const frame = interpStack.pop();
          lexInterpolatedTail(frame.startLine);
        }
        continue;
      }
    }

    // Raw string `r#*"..."#*`
    if (ch === "r") {
      let k = 0;
      let j = i + 1;
      while (j < n && source[j] === "#") {
        k += 1;
        j += 1;
      }
      if (j < n && source[j] === '"') {
        const startLine = line;
        const startIdx = i;
        i = j + 1; // after opening `"`
        let closed = false;
        while (i < n) {
          if (source[i] === "\n") {
            line += 1;
            i += 1;
            continue;
          }
          if (source[i] === '"') {
            let m = 0;
            while (m < k && i + 1 + m < n && source[i + 1 + m] === "#") {
              m += 1;
            }
            if (m === k) {
              i = i + 1 + k;
              closed = true;
              break;
            }
          }
          i += 1;
        }
        if (!closed) {
          findings.push({
            code: "LEXER_UNCLOSED_RAW_STRING",
            severity: "error",
            line: startLine,
            detail: "Chaine brute r#\"...\"# non fermee avant la fin du fichier.",
          });
        } else {
          tokens.push({
            kind: "RAW_STRING",
            text: source.slice(startIdx, i),
            value: "",
            line: startLine,
            escaped: false,
            spaceBefore: hadSpace,
          });
        }
        hadSpace = false;
        continue;
      }
    }

    // Interpolated string `s!"..."`, `m!"..."`, `f!"..."`
    if (
      (ch === "s" || ch === "m" || ch === "f") &&
      i + 2 < n &&
      source[i + 1] === "!" &&
      source[i + 2] === '"'
    ) {
      const startLine = line;
      i += 3;
      lexInterpolatedTail(startLine);
      continue;
    }

    // Standard string `"..."`
    if (ch === '"') {
      const startLine = line;
      const startIdx = i;
      i += 1;
      let closed = false;
      while (i < n) {
        if (source[i] === "\n") {
          line += 1;
          i += 1;
          continue;
        }
        if (source[i] === "\\") {
          if (i + 1 < n) {
            if (source[i + 1] === "\n") line += 1;
            i += 2;
          } else {
            i += 1;
          }
          continue;
        }
        if (source[i] === '"') {
          i += 1;
          closed = true;
          break;
        }
        i += 1;
      }
      if (!closed) {
        findings.push({
          code: "LEXER_UNCLOSED_STRING",
          severity: "error",
          line: startLine,
          detail: "Chaine de caracteres \"...\" non fermee avant la fin du fichier.",
        });
      } else {
        tokens.push({
          kind: "STRING",
          text: source.slice(startIdx, i),
          value: "",
          line: startLine,
          escaped: false,
          spaceBefore: hadSpace,
        });
      }
      hadSpace = false;
      continue;
    }

    // Escaped identifier `«...»` (U+00AB .. U+00BB)
    if (ch === "«") {
      const startLine = line;
      const startIdx = i;
      i += 1;
      const contentStart = i;
      let closed = false;
      while (i < n) {
        if (source[i] === "\n") {
          line += 1;
          i += 1;
          continue;
        }
        if (source[i] === "»") {
          const inner = source.slice(contentStart, i);
          i += 1;
          closed = true;
          tokens.push({
            kind: "IDENT",
            text: source.slice(startIdx, i),
            value: inner,
            line: startLine,
            escaped: true,
            spaceBefore: hadSpace,
          });
          break;
        }
        i += 1;
      }
      if (!closed) {
        findings.push({
          code: "LEXER_UNCLOSED_ESCAPED_IDENT",
          severity: "error",
          line: startLine,
          detail: "Identifiant echappe «...» non ferme avant la fin du fichier.",
        });
      }
      hadSpace = false;
      continue;
    }

    // Multi-char symbols (checked BEFORE char lit so `∑'` is atomic!)
    let matchedMulti = null;
    for (const sym of MULTI_CHAR_SYMBOLS) {
      if (source.startsWith(sym, i)) {
        matchedMulti = sym;
        break;
      }
    }
    if (matchedMulti !== null) {
      tokens.push({
        kind: "SYMBOL",
        text: matchedMulti,
        value: matchedMulti,
        line,
        escaped: false,
        spaceBefore: hadSpace,
      });
      i += matchedMulti.length;
      hadSpace = false;
      continue;
    }

    // Char literal `'c'` / `'\''` / `'\"'` / `'"'` / `'\xHH'` / `'\uHHHH'`
    if (ch === "'") {
      const len = matchCharLitLength(source, i);
      if (len > 0) {
        const rawLit = source.slice(i, i + len);
        tokens.push({
          kind: "CHAR_LIT",
          text: rawLit,
          value: rawLit,
          line,
          escaped: false,
          spaceBefore: hadSpace,
        });
        i += len;
        hadSpace = false;
        continue;
      }
      tokens.push({
        kind: "SYMBOL",
        text: "'",
        value: "'",
        line,
        escaped: false,
        spaceBefore: hadSpace,
      });
      i += 1;
      hadSpace = false;
      continue;
    }

    // Hash commands `#eval`, `#reduce`, `#print`, `#check`, etc.
    if (ch === "#" && i + 1 < n && isAsciiIdentStart(source.charCodeAt(i + 1))) {
      const startIdx = i;
      i += 2;
      while (i < n && isAsciiIdentPart(source.charCodeAt(i))) {
        i += 1;
      }
      const rawCmd = source.slice(startIdx, i);
      tokens.push({
        kind: "HASH_CMD",
        text: rawCmd,
        value: rawCmd,
        line,
        escaped: false,
        spaceBefore: hadSpace,
      });
      hadSpace = false;
      continue;
    }

    // Numbers
    const cp = source.codePointAt(i);
    if (isAsciiDigit(cp)) {
      const startIdx = i;
      if (ch === "0" && i + 1 < n && (source[i + 1] === "x" || source[i + 1] === "X" || source[i + 1] === "b" || source[i + 1] === "B" || source[i + 1] === "o" || source[i + 1] === "O")) {
        i += 2;
        while (i < n && (isHexDigit(source.charCodeAt(i)) || source[i] === "_")) {
          i += 1;
        }
      } else {
        i += 1;
        while (i < n && (isAsciiDigit(source.charCodeAt(i)) || source[i] === "_")) {
          i += 1;
        }
        if (i + 1 < n && source[i] === "." && isAsciiDigit(source.charCodeAt(i + 1))) {
          i += 1;
          while (i < n && (isAsciiDigit(source.charCodeAt(i)) || source[i] === "_")) {
            i += 1;
          }
        }
      }
      const rawNum = source.slice(startIdx, i);
      tokens.push({
        kind: "NUMBER",
        text: rawNum,
        value: rawNum,
        line,
        escaped: false,
        spaceBefore: hadSpace,
      });
      hadSpace = false;
      continue;
    }

    // Identifiers
    if (isIdentStart(cp)) {
      const startIdx = i;
      i += cp > 0xffff ? 2 : 1;
      while (i < n) {
        const nextCp = source.codePointAt(i);
        if (!isIdentPart(nextCp)) break;
        i += nextCp > 0xffff ? 2 : 1;
      }
      const rawIdent = source.slice(startIdx, i);
      tokens.push({
        kind: "IDENT",
        text: rawIdent,
        value: rawIdent,
        line,
        escaped: false,
        spaceBefore: hadSpace,
      });
      hadSpace = false;
      continue;
    }

    // Single-codepoint symbol / punctuation
    const step = cp > 0xffff ? 2 : 1;
    const rawSym = source.slice(i, i + step);
    tokens.push({
      kind: "SYMBOL",
      text: rawSym,
      value: rawSym,
      line,
      escaped: false,
      spaceBefore: hadSpace,
    });
    i += step;
    hadSpace = false;
  }

  if (interpStack.length > 0) {
    findings.push({
      code: "LEXER_UNCLOSED_STRING",
      severity: "error",
      line: interpStack[0].startLine,
      detail: "Chaine interpolee non fermee avant la fin du fichier (accolade { non fermee).",
    });
  }

  return tokens;
}

// --- Toolchain Verification ---

function compareSemver(a, b) {
  if (a.major !== b.major) return a.major - b.major;
  if (a.minor !== b.minor) return a.minor - b.minor;
  return a.patch - b.patch;
}

export function checkToolchain(toolchainStr) {
  const findings = [];
  if (typeof toolchainStr !== "string" || toolchainStr.trim() === "") {
    findings.push({
      code: "TOOLCHAIN_MISSING",
      severity: "error",
      line: 1,
      detail: "Chaine lean-toolchain manquante ou vide.",
    });
    return { ok: false, version: null, findings };
  }

  const trimmed = toolchainStr.trim();
  const match = trimmed.match(/^(?:leanprover\/lean4:)?v?(\d+)\.(\d+)\.(\d+)(?:-([0-9A-Za-z.-]+))?$/);
  if (!match) {
    findings.push({
      code: "TOOLCHAIN_INVALID_FORMAT",
      severity: "error",
      line: 1,
      detail: `Format de toolchain Lean non reconnu : ${trimmed}.`,
    });
    return { ok: false, version: null, findings };
  }

  const major = Number(match[1]);
  const minor = Number(match[2]);
  const patch = Number(match[3]);
  const prerelease = match[4] ?? null;
  const version = `${major}.${minor}.${patch}`;

  if (compareSemver({ major, minor, patch }, MIN_LEAN_VERSION) < 0) {
    findings.push({
      code: "TOOLCHAIN_TOO_OLD",
      severity: "error",
      line: 1,
      detail: `Version Lean ${version} inferieure au minimum requis (>= 4.20.0).`,
    });
  }

  const vuln = VULNERABLE_VERSIONS.get(version);
  if (vuln) {
    findings.push({
      code: vuln.code,
      severity: "error",
      line: 1,
      detail: vuln.detail,
    });
  }

  if (prerelease !== null) {
    findings.push({
      code: "TOOLCHAIN_PRERELEASE",
      severity: "warning",
      line: 1,
      detail: `Toolchain pre-release detectee (${version}-${prerelease}).`,
    });
  }

  return {
    ok: findings.every((f) => f.severity !== "error"),
    version,
    findings,
  };
}

// --- Token Helpers ---

const DECL_MODIFIERS = new Set([
  "private", "protected", "noncomputable", "unsafe", "partial",
  "local", "scoped", "nonrec",
]);

const TOP_LEVEL_CMD_HEADS = new Set([
  "theorem", "lemma", "def", "abbrev", "structure", "class", "inductive",
  "opaque", "axiom", "constant", "instance", "example", "namespace", "section",
  "end", "open", "export", "variable", "include", "omit", "universe",
  "set_option", "attribute", "import", "macro", "macro_rules", "elab",
  "elab_rules", "syntax", "declare_syntax_cat", "notation", "infix",
  "infixl", "infixr", "prefix", "postfix", "initialize", "builtin_initialize",
  "mutual", "run_cmd", "run_meta", "run_elab", "private", "protected",
  "noncomputable", "unsafe", "partial", "local", "scoped",
]);

const STANDARD_NAMESPACE_ROOTS = new Set([
  "Mathlib", "Init", "Nat", "Std", "Lean", "Batteries", "Core",
  "Int", "Rat", "Real", "Prop", "Eq", "Set", "Finset", "Classical",
]);

const DANGEROUS_OPEN_ROOTS = new Set([
  "Mathlib", "Init", "Std", "Lean", "Batteries",
]);

const CORE_RESERVED_NAMES = new Set([
  "Nat.Prime", "Prime", "False", "True", "Not", "And", "Or", "Iff",
  "Eq", "HEq", "Nat", "ℕ", "Int", "ℤ", "Rat", "ℚ", "Real", "ℝ", "ℂ",
  "PNat", "Bool", "Prop",
  "Decidable", "DecidableEq", "Set.Infinite", "Infinite",
]);

const DEF_RESERVED_NAMES = new Set([
  ...CORE_RESERVED_NAMES,
  "Collatz",
]);

const BINDER_RESERVED_NAMES = new Set([
  "Prime", "False", "True", "Nat", "Collatz", "Eq", "Prop", "Decidable",
]);

const DECIDABLE_CLASS_NAMES = new Set([
  "Decidable", "DecidableEq", "DecidablePred", "DecidableRel",
]);

const CORE_POISONABLE_CLASSES = new Set([
  "BEq", "LE", "LT", "Ord", "HAdd", "HSub", "HMul", "HDiv", "HMod", "HPow",
  "Add", "Sub", "Mul", "Div", "Mod", "OfNat",
]);

const STANDARD_SCALAR_TYPES = new Set([
  "Nat", "ℕ", "Int", "ℤ", "Bool", "Rat", "ℚ", "Real", "ℝ", "Fin", "Prop",
]);

const STANDARD_IMPORT_ROOTS = new Set([
  "Init", "Std", "Mathlib", "Batteries",
]);

const STANDARD_DECIDABLE_TARGETS = new Set([
  "Nat", "ℕ", "Int", "ℤ", "Bool", "Prime", "Nat.Prime", "False", "True", "Eq", "Prop",
]);

const DANGEROUS_ATTR_MAP = new Map([
  ["implemented_by", { code: "KERNEL_BYPASS_IMPLEMENTED_BY", detail: "Attribut @[implemented_by] detecte (substitution d'implementation)." }],
  ["extern", { code: "KERNEL_BYPASS_EXTERN", detail: "Attribut @[extern] detecte (liaison externe)." }],
  ["csimp", { code: "KERNEL_BYPASS_CSIMP", detail: "Attribut @[csimp] detecte (reecriture compilateur hors noyau)." }],
  ["export", { code: "KERNEL_BYPASS_EXPORT", detail: "Attribut @[export] detecte (export FFI/compilateur)." }],
  ["init", { code: "KERNEL_BYPASS_INITIALIZE", detail: "Attribut @[init] detecte (execution a l'initialisation)." }],
  ["builtin_init", { code: "KERNEL_BYPASS_INITIALIZE", detail: "Attribut @[builtin_init] detecte (execution a l'initialisation)." }],
  ["macro", { code: "KERNEL_BYPASS_MACRO", detail: "Attribut @[macro] detecte (reecriture macro custom)." }],
  ["macro_expander", { code: "KERNEL_BYPASS_MACRO", detail: "Attribut @[macro_expander] detecte (reecriture macro custom)." }],
  ["builtin_macro_expander", { code: "KERNEL_BYPASS_MACRO", detail: "Attribut @[builtin_macro_expander] detecte (reecriture macro custom)." }],
  ["term_elab", { code: "KERNEL_BYPASS_ELAB", detail: "Attribut @[term_elab] detecte (elaborateur custom)." }],
  ["command_elab", { code: "KERNEL_BYPASS_ELAB", detail: "Attribut @[command_elab] detecte (elaborateur de commande custom)." }],
  ["tactic", { code: "KERNEL_BYPASS_ELAB", detail: "Attribut @[tactic] detecte (tactique elaborateur custom)." }],
  ["delab", { code: "KERNEL_BYPASS_ELAB", detail: "Attribut @[delab] detecte (delaborateur custom)." }],
  ["app_unexpander", { code: "KERNEL_BYPASS_ELAB", detail: "Attribut @[app_unexpander] detecte (reecriture d'affichage custom)." }],
]);

function computeDepthAndAttrEnd(tokens) {
  // Returns per-token bracket depth BEFORE token, and marks `]` that closes `@[...]`
  const depths = new Array(tokens.length).fill(0);
  const closesAttrBlock = new Array(tokens.length).fill(false);
  const stack = []; // entries: { close, isAttr }

  const openToClose = new Map([
    ["(", ")"], ["{", "}"], ["[", "]"], ["@[", "]"],
    ["{{", "}}"], ["⦃", "⦄"], ["⟨", "⟩"],
  ]);
  const closeSet = new Set([")", "}", "]", "}}", "⦄", "⟩"]);

  for (let i = 0; i < tokens.length; i += 1) {
    const t = tokens[i];
    depths[i] = stack.length;
    if (t.kind === "SYMBOL") {
      if (openToClose.has(t.value)) {
        const isSpaceAttr =
          t.value === "[" && i > 0 && tokens[i - 1].kind === "SYMBOL" && tokens[i - 1].value === "@";
        stack.push({ close: openToClose.get(t.value), isAttr: t.value === "@[" || isSpaceAttr });
      } else if (closeSet.has(t.value)) {
        // Pop matching frame if present
        for (let s = stack.length - 1; s >= 0; s -= 1) {
          if (stack[s].close === t.value) {
            const popped = stack[s];
            stack.length = s;
            if (popped.isAttr && stack.length === 0) {
              closesAttrBlock[i] = true;
            }
            break;
          }
        }
      }
    }
  }
  return { depths, closesAttrBlock };
}

function isCmdStart(tokens, i, depths, closesAttrBlock) {
  if (depths[i] !== 0) return false;
  if (i === 0) return true;
  const prev = tokens[i - 1];
  const cur = tokens[i];
  if (prev.line < cur.line) return true;
  if (prev.kind === "SYMBOL" && prev.value === ";") return true;
  if (prev.kind === "IDENT" && !prev.escaped && (prev.value === "in" || prev.value === "where")) return true;
  if (prev.kind === "IDENT" && !prev.escaped && DECL_MODIFIERS.has(prev.value)) return true;
  if (closesAttrBlock[i - 1]) return true;
  return false;
}

function isPrecededByDot(tokens, i) {
  return i > 0 && tokens[i - 1].kind === "SYMBOL" && tokens[i - 1].value === ".";
}

function readQualifiedName(tokens, startIdx) {
  // Reads IDENT (. IDENT)* starting at startIdx, returning { parts, full, endIdx }
  if (startIdx >= tokens.length || tokens[startIdx].kind !== "IDENT") {
    return null;
  }
  const parts = [tokens[startIdx].value];
  let idx = startIdx + 1;
  while (
    idx + 1 < tokens.length &&
    tokens[idx].kind === "SYMBOL" &&
    tokens[idx].value === "." &&
    tokens[idx + 1].kind === "IDENT"
  ) {
    parts.push(tokens[idx + 1].value);
    idx += 2;
  }
  return { parts, full: parts.join("."), endIdx: idx };
}

function findMatchingBracket(tokens, openIdx) {
  const openVal = tokens[openIdx].value;
  const closeMap = new Map([
    ["(", ")"], ["{", "}"], ["[", "]"], ["@[", "]"],
    ["{{", "}}"], ["⦃", "⦄"], ["⟨", "⟩"],
  ]);
  const closeVal = closeMap.get(openVal);
  if (!closeVal) return -1;

  const stack = [closeVal];
  for (let i = openIdx + 1; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t.kind === "SYMBOL") {
      if (closeMap.has(t.value)) {
        stack.push(closeMap.get(t.value));
      } else if (t.value === stack[stack.length - 1]) {
        stack.pop();
        if (stack.length === 0) return i;
      }
    }
  }
  return -1;
}

function splitTopLevelCommas(slice) {
  const items = [];
  let cur = [];
  let depth = 0;
  const opens = new Set(["(", "{", "[", "@[", "{{", "⦃", "⟨"]);
  const closes = new Set([")", "}", "]", "}}", "⦄", "⟩"]);
  for (const t of slice) {
    if (t.kind === "SYMBOL" && opens.has(t.value)) {
      depth += 1;
      cur.push(t);
    } else if (t.kind === "SYMBOL" && closes.has(t.value)) {
      if (depth > 0) depth -= 1;
      cur.push(t);
    } else if (depth === 0 && t.kind === "SYMBOL" && t.value === ",") {
      items.push(cur);
      cur = [];
    } else {
      cur.push(t);
    }
  }
  if (cur.length > 0) items.push(cur);
  return items;
}

// --- Attribute Scanner (`@[...]` and `attribute [...]`) ---

function scanAttributeEntries(innerTokens, blockLine, outerScope, findings, attachedToRange) {
  const entries = splitTopLevelCommas(innerTokens);
  for (const entry of entries) {
    if (entry.length === 0) continue;
    let idx = 0;
    let scope = outerScope;
    // Skip optional `-` (attribute removal) or `local`/`scoped` modifiers inside `[...]`
    let isRemoval = false;
    while (idx < entry.length) {
      const tk = entry[idx];
      if (tk.kind === "SYMBOL" && tk.value === "-") {
        isRemoval = true;
        idx += 1;
      } else if (tk.kind === "IDENT" && !tk.escaped && (tk.value === "local" || tk.value === "scoped")) {
        scope = tk.value;
        idx += 1;
      } else {
        break;
      }
    }
    if (isRemoval || idx >= entry.length) continue;
    const head = entry[idx];
    if (head.kind !== "IDENT") continue;
    const attrName = head.value;
    const rule = DANGEROUS_ATTR_MAP.get(attrName);
    if (rule) {
      findings.push({
        code: rule.code,
        severity: "error",
        line: head.line || blockLine,
        detail: rule.detail,
      });
    }
    if ((attrName === "instance" || attrName === "default_instance") && attachedToRange) {
      attachedToRange.hasInstanceAttr = true;
      if (scope === "local" || scope === "scoped") {
        attachedToRange.isLocalOrScoped = true;
      }
    }
  }
}

// --- `set_option` Analyzer ---

function analyzeSetOption(tokens, i, findings) {
  const optLine = tokens[i].line;
  const qname = readQualifiedName(tokens, i + 1);
  if (!qname) {
    findings.push({
      code: "SET_OPTION_DANGEROUS",
      severity: "error",
      line: optLine,
      detail: "Commande set_option malformee ou sans nom d'option.",
    });
    return i + 1;
  }
  const optName = qname.full;
  const valTok = qname.endIdx < tokens.length ? tokens[qname.endIdx] : null;
  const valIsSameOrNextVal =
    valTok &&
    (valTok.line === optLine ||
      (valTok.line === optLine + 1 &&
        (valTok.kind === "NUMBER" ||
          valTok.kind === "STRING" ||
          (valTok.kind === "IDENT" && !TOP_LEVEL_CMD_HEADS.has(valTok.value)))));
  const valText = valIsSameOrNextVal ? valTok.value : null;

  // Benign display options
  if (optName.startsWith("pp.")) {
    return qname.endIdx;
  }

  // autoImplicit / relaxedAutoImplicit
  if (optName === "autoImplicit" || optName === "relaxedAutoImplicit") {
    if (valText === "false") return qname.endIdx;
    findings.push({
      code: "SET_OPTION_AUTO_IMPLICIT",
      severity: "error",
      line: optLine,
      detail: `Option dangereuse set_option ${optName} ${valText ?? ""} (injection possible d'implicites).`,
    });
    return qname.endIdx;
  }

  // linter.*
  if (optName.startsWith("linter.")) {
    if (valText === "true") return qname.endIdx;
    findings.push({
      code: "SET_OPTION_LINTER_DISABLED",
      severity: "error",
      line: optLine,
      detail: `Desactivation de linter detectee : set_option ${optName} ${valText ?? ""}.`,
    });
    return qname.endIdx;
  }

  // Hardening boolean options
  const hardeningTrue = new Set([
    "warningAsError", "sorryAsError", "hygiene", "quotPrecheck", "checkBinderAnnotations",
  ]);
  if (hardeningTrue.has(optName)) {
    if (valText === "true") return qname.endIdx;
    findings.push({
      code: "SET_OPTION_DANGEROUS",
      severity: "error",
      line: optLine,
      detail: `Affaiblissement de garde detecte : set_option ${optName} ${valText ?? ""}.`,
    });
    return qname.endIdx;
  }

  // Debug / compiler / trust / Elab options
  if (
    optName.startsWith("debug.") ||
    optName.startsWith("compiler.") ||
    optName === "trustCompiler" ||
    optName === "Elab.async"
  ) {
    if (optName.startsWith("debug.") && valText === "false") {
      return qname.endIdx;
    }
    findings.push({
      code: "SET_OPTION_DANGEROUS",
      severity: "error",
      line: optLine,
      detail: `Option noyau/compilateur dangereuse detectee : set_option ${optName} ${valText ?? ""}.`,
    });
    return qname.endIdx;
  }

  // Resource limits
  const resourceLimits = new Map([
    ["maxHeartbeats", 20000000],
    ["maxRecDepth", 1000000],
    ["synthInstance.maxHeartbeats", 20000000],
    ["synthInstance.maxSize", 1000000],
  ]);
  if (resourceLimits.has(optName)) {
    const cap = resourceLimits.get(optName);
    if (valTok && valTok.kind === "NUMBER" && /^\d+$/.test(valText)) {
      const num = Number(valText);
      if (num === 0) {
        findings.push({
          code: "SET_OPTION_RESOURCE_UNBOUNDED",
          severity: "error",
          line: optLine,
          detail: `Limite desactivee (0 = infini) : set_option ${optName} 0.`,
        });
      } else if (num > cap) {
        findings.push({
          code: "SET_OPTION_RESOURCE_EXCESSIVE",
          severity: "error",
          line: optLine,
          detail: `Limite excessive : set_option ${optName} ${num} (> ${cap}).`,
        });
      } else {
        findings.push({
          code: "SET_OPTION_RESOURCE_LIMIT",
          severity: "warning",
          line: optLine,
          detail: `Modification de limite de calcul : set_option ${optName} ${num}.`,
        });
      }
    } else {
      findings.push({
        code: "SET_OPTION_RESOURCE_EXCESSIVE",
        severity: "error",
        line: optLine,
        detail: `Valeur non numerique pour set_option ${optName} ${valText ?? ""}.`,
      });
    }
    return qname.endIdx;
  }

  // Any other non-standard option -> warning
  findings.push({
    code: "SET_OPTION_NONSTANDARD",
    severity: "warning",
    line: optLine,
    detail: `Option non standard detectee : set_option ${optName} ${valText ?? ""}.`,
  });
  return qname.endIdx;
}

// --- `variable` Binder Analysis (for generic mode) ---

function readStatementSliceUntilNextCmd(tokens, startIdx, depths, closesAttrBlock) {
  let end = startIdx + 1;
  while (end < tokens.length) {
    if (depths[end] === 0 && isCmdStart(tokens, end, depths, closesAttrBlock)) {
      const tk = tokens[end];
      if (
        tk.kind === "HASH_CMD" ||
        (tk.kind === "SYMBOL" && tk.value === "@[") ||
        (tk.kind === "IDENT" && !tk.escaped && TOP_LEVEL_CMD_HEADS.has(tk.value))
      ) {
        break;
      }
    }
    end += 1;
  }
  return tokens.slice(startIdx + 1, end);
}

function isPureTypeOrAlgebraicVarBinder(group) {
  // Checks whether a `variable` binder group is purely a Type/Sort universe binder
  // like `{α : Type*}` / `(R : Type u)` or a standard algebraic typeclass `[Ring R]`
  // (never `[Fact ...]`, never `[Decidable ...]`, never Prop/value hypotheses).
  const toks = group.tokens;
  if (toks.length === 0) return false;
  if (group.kind === "[") {
    // Check head class name inside `[ ... ]` (after optional `name :`)
    let start = 0;
    const colonIdx = findTopLevelColonTokens(toks);
    if (colonIdx !== -1) start = colonIdx + 1;
    if (start >= toks.length || toks[start].kind !== "IDENT") return false;
    const head = toks[start].value;
    if (head === "Fact" || head === "Decidable" || head === "DecidablePred" || head === "DecidableRel") {
      return false;
    }
    // Check for False / Empty / equality inside `[...]`
    for (let k = start; k < toks.length; k += 1) {
      if (toks[k].kind === "IDENT" && (toks[k].value === "False" || toks[k].value === "Empty")) {
        return false;
      }
    }
    return true;
  }
  if (group.kind === "(" || group.kind === "{") {
    const colonIdx = findTopLevelColonTokens(toks);
    if (colonIdx === -1) return false;
    const typeToks = toks.slice(colonIdx + 1);
    if (typeToks.length === 0) return false;
    if (typeToks[0].kind === "IDENT" && (typeToks[0].value === "Type" || typeToks[0].value === "Sort")) {
      return true;
    }
    return false;
  }
  return false;
}

// --- Core Bypass & Structural Scanner ---

function scanBypassesAndStructure(tokens, conjecture, findings) {
  const { depths, closesAttrBlock } = computeDepthAndAttrEnd(tokens);
  const n = tokens.length;
  const deferredLocalInstances = [];
  const importedRoots = new Set();

  // Pre-scan imports so we know whether Mathlib is imported
  for (let i = 0; i < n; i += 1) {
    if (tokens[i].kind === "IDENT" && !tokens[i].escaped && tokens[i].value === "import" && isCmdStart(tokens, i, depths, closesAttrBlock)) {
      const qn = readQualifiedName(tokens, i + 1);
      if (qn) importedRoots.add(qn.parts[0]);
    }
  }
  const hasMathlibImport = importedRoots.has("Mathlib");

  // 1. Homoglyph check on EVERY IDENT token
  for (let i = 0; i < n; i += 1) {
    const t = tokens[i];
    if (t.kind === "IDENT") {
      const msg = checkIdentHomoglyph(t.value);
      if (msg) {
        findings.push({
          code: "UNICODE_HOMOGLYPH_IDENT",
          severity: "error",
          line: t.line,
          detail: msg,
        });
      }
    }
  }

  // Track attribute blocks attached to upcoming declarations
  let pendingAttrInfo = null;

  for (let i = 0; i < n; i += 1) {
    const t = tokens[i];
    const cmdStart = isCmdStart(tokens, i, depths, closesAttrBlock);
    const afterDot = isPrecededByDot(tokens, i);

    // Clear pendingAttrInfo only on an unrelated top-level command outside attribute blocks
    if (
      pendingAttrInfo !== null &&
      i > pendingAttrInfo.endIdx &&
      depths[i] === 0 &&
      !closesAttrBlock[i] &&
      !(t.kind === "SYMBOL" && (t.value === "@[" || (t.value === "@" && i + 1 < n && tokens[i + 1].value === "["))) &&
      !(t.kind === "IDENT" && !t.escaped && DECL_MODIFIERS.has(t.value)) &&
      t.value !== "instance" &&
      t.value !== "def" &&
      t.value !== "abbrev" &&
      t.value !== "theorem" &&
      t.value !== "lemma"
    ) {
      pendingAttrInfo = null;
    }

    // --- Attributes `@[...]` or `@ [...]` ---
    if (
      (t.kind === "SYMBOL" && t.value === "@[") ||
      (t.kind === "SYMBOL" && t.value === "@" && i + 1 < n && tokens[i + 1].kind === "SYMBOL" && tokens[i + 1].value === "[")
    ) {
      const openIdx = t.value === "@[" ? i : i + 1;
      const closeIdx = findMatchingBracket(tokens, openIdx);
      const inner = closeIdx !== -1 ? tokens.slice(openIdx + 1, closeIdx) : tokens.slice(openIdx + 1);
      const attrInfo = { endIdx: closeIdx !== -1 ? closeIdx : n - 1, hasInstanceAttr: false, isLocalOrScoped: false, line: t.line };
      scanAttributeEntries(inner, t.line, null, findings, attrInfo);
      if (attrInfo.hasInstanceAttr) {
        pendingAttrInfo = attrInfo;
      } else if (pendingAttrInfo !== null) {
        pendingAttrInfo.endIdx = Math.max(pendingAttrInfo.endIdx, attrInfo.endIdx);
      }
      continue;
    }

    // --- `attribute [...]` command ---
    if (cmdStart && t.kind === "IDENT" && !t.escaped && t.value === "attribute") {
      let outerScope = null;
      if (i > 0 && tokens[i - 1].kind === "IDENT" && !tokens[i - 1].escaped) {
        if (tokens[i - 1].value === "local" || tokens[i - 1].value === "scoped") {
          outerScope = tokens[i - 1].value;
        }
      }
      if (i + 1 < n && tokens[i + 1].kind === "SYMBOL" && tokens[i + 1].value === "[") {
        const closeIdx = findMatchingBracket(tokens, i + 1);
        const inner = closeIdx !== -1 ? tokens.slice(i + 2, closeIdx) : tokens.slice(i + 2);
        const attrInfo = { endIdx: closeIdx !== -1 ? closeIdx : n - 1, hasInstanceAttr: false, isLocalOrScoped: outerScope !== null, line: t.line };
        scanAttributeEntries(inner, t.line, outerScope, findings, attrInfo);
        if (attrInfo.hasInstanceAttr) {
          const stmt = readStatementSliceUntilNextCmd(tokens, closeIdx !== -1 ? closeIdx : i + 1, depths, closesAttrBlock);
          for (let s = 0; s < stmt.length; s += 1) {
            if (stmt[s].kind === "IDENT") {
              const qn = readQualifiedName(stmt, s);
              if (qn) {
                deferredLocalInstances.push({
                  name: qn.full,
                  shortName: qn.parts[qn.parts.length - 1],
                  line: t.line,
                  isLocalOrScoped: attrInfo.isLocalOrScoped,
                });
                s = qn.endIdx - 1;
              }
            }
          }
        }
      }
      continue;
    }

    // --- Hash commands (`#eval`, `#reduce`) ---
    if (t.kind === "HASH_CMD") {
      if (t.value === "#eval") {
        findings.push({
          code: "KERNEL_BYPASS_EVAL",
          severity: "error",
          line: t.line,
          detail: "Commande #eval detectee (execution hors noyau a la compilation).",
        });
      } else if (t.value === "#reduce") {
        findings.push({
          code: "KERNEL_BYPASS_REDUCE",
          severity: "error",
          line: t.line,
          detail: "Commande #reduce detectee (evaluation directe dans le fichier soumis).",
        });
      }
      continue;
    }
    if (t.kind === "SYMBOL" && t.value === "#" && i + 1 < n && tokens[i + 1].kind === "IDENT") {
      const nxt = tokens[i + 1].value;
      if (nxt === "eval") {
        findings.push({
          code: "KERNEL_BYPASS_EVAL",
          severity: "error",
          line: t.line,
          detail: "Commande # eval detectee (execution hors noyau a la compilation).",
        });
      } else if (nxt === "reduce") {
        findings.push({
          code: "KERNEL_BYPASS_REDUCE",
          severity: "error",
          line: t.line,
          detail: "Commande # reduce detectee.",
        });
      }
      continue;
    }

    if (t.kind !== "IDENT") continue;

    const val = t.value;

    // --- Unconditional identifier/keyword bypass checks ---
    if (!afterDot) {
      if (val === "sorry") {
        findings.push({
          code: "KERNEL_BYPASS_SORRY",
          severity: "error",
          line: t.line,
          detail: "Mot-cle sorry detecte (preuve incomplete).",
        });
      } else if (val === "admit") {
        findings.push({
          code: "KERNEL_BYPASS_ADMIT",
          severity: "error",
          line: t.line,
          detail: "Tactique admit detectee (preuve incomplete).",
        });
      } else if (val === "axiom" && !t.escaped) {
        findings.push({
          code: "KERNEL_BYPASS_AXIOM",
          severity: "error",
          line: t.line,
          detail: "Declaration axiom detectee (axiome externe non prouve).",
        });
      } else if (val === "opaque" && !t.escaped) {
        findings.push({
          code: "KERNEL_BYPASS_OPAQUE",
          severity: "error",
          line: t.line,
          detail: "Declaration opaque detectee (definition opaque non justifiee).",
        });
      } else if (val === "unsafe" && !t.escaped) {
        findings.push({
          code: "KERNEL_BYPASS_UNSAFE",
          severity: "error",
          line: t.line,
          detail: "Modificateur unsafe detecte (contournement des garanties du noyau).",
        });
      } else if (val === "native_decide") {
        findings.push({
          code: "KERNEL_BYPASS_NATIVE_DECIDE",
          severity: "error",
          line: t.line,
          detail: "Tactique native_decide detectee (confiance au compilateur requise).",
        });
      } else if (val === "bv_decide") {
        findings.push({
          code: "KERNEL_BYPASS_BV_DECIDE",
          severity: "error",
          line: t.line,
          detail: "Tactique bv_decide detectee (repose sur Lean.ofReduceBool / solveur externe).",
        });
      } else if (val === "decide" && !t.escaped) {
        // Detect modern Lean 4 `decide +native` (including `decide +revert +native`)
        let k = i + 1;
        while (k + 1 < n && tokens[k].line === t.line && tokens[k].kind === "SYMBOL" && tokens[k].value === "+" && tokens[k + 1].kind === "IDENT") {
          if (tokens[k + 1].value === "native") {
            findings.push({
              code: "KERNEL_BYPASS_NATIVE_DECIDE",
              severity: "error",
              line: t.line,
              detail: "Tactique decide +native detectee (alias de native_decide, confiance compilateur requise).",
            });
            break;
          }
          k += 2;
        }
      } else if (val === "initialize" || val === "builtin_initialize") {
        if (!t.escaped) {
          findings.push({
            code: "KERNEL_BYPASS_INITIALIZE",
            severity: "error",
            line: t.line,
            detail: `Declaration ${val} detectee (execution a l'initialisation).`,
          });
        }
      } else if (val === "run_cmd" || val === "run_meta" || val === "run_elab" || val === "by_elab") {
        if (!t.escaped) {
          findings.push({
            code: "KERNEL_BYPASS_RUN_CMD",
            severity: "error",
            line: t.line,
            detail: `Directive metaprogrammation ${val} detectee (execution arbitraire a l'elaboration).`,
          });
        }
      } else if (val === "macro_rules" || (val === "macro" && cmdStart)) {
        if (!t.escaped) {
          findings.push({
            code: "KERNEL_BYPASS_MACRO",
            severity: "error",
            line: t.line,
            detail: `Declaration ${val} custom detectee (risque de reecriture a la compilation).`,
          });
        }
      } else if (val === "elab_rules" || (val === "elab" && cmdStart)) {
        if (!t.escaped) {
          findings.push({
            code: "KERNEL_BYPASS_ELAB",
            severity: "error",
            line: t.line,
            detail: `Declaration ${val} custom detectee (risque d'execution a l'elaboration).`,
          });
        }
      } else if (val === "declare_syntax_cat" || (val === "syntax" && cmdStart)) {
        if (!t.escaped) {
          findings.push({
            code: "KERNEL_BYPASS_SYNTAX",
            severity: "error",
            line: t.line,
            detail: `Declaration ${val} custom detectee (extension syntaxique non standard).`,
          });
        }
      } else if (
        val === "notation" ||
        val === "infix" ||
        val === "infixl" ||
        val === "infixr" ||
        val === "prefix" ||
        val === "postfix"
      ) {
        if (!t.escaped && cmdStart) {
          findings.push({
            code: "KERNEL_BYPASS_NOTATION",
            severity: "error",
            line: t.line,
            detail: `Declaration ${val} custom detectee (redefinition syntaxique possible de l'enonce).`,
          });
        }
      } else if (val === "constant" && !t.escaped && cmdStart) {
        if (i + 1 < n && tokens[i + 1].kind === "IDENT") {
          findings.push({
            code: "KERNEL_BYPASS_CONSTANT",
            severity: "error",
            line: t.line,
            detail: "Declaration constant detectee (declaration sans corps / axiomatique).",
          });
        }
      } else if (val === "partial" && !t.escaped && cmdStart) {
        if (
          i + 1 < n &&
          tokens[i + 1].kind === "IDENT" &&
          ["def", "instance", "abbrev", "theorem", "lemma", "mutual", "private", "protected", "noncomputable", "unsafe"].includes(tokens[i + 1].value)
        ) {
          findings.push({
            code: "KERNEL_BYPASS_PARTIAL",
            severity: "error",
            line: t.line,
            detail: "Modificateur partial detecte (terminaison non prouvee / definition opaque au noyau).",
          });
        }
      }
    }

    // --- Qualified or bare internal compiler/axiom symbols (including escaped `«...»`) ---
    if (val === "ofReduceBool" || val === "ofReduceNat") {
      findings.push({
        code: "KERNEL_BYPASS_OF_REDUCE_BOOL",
        severity: "error",
        line: t.line,
        detail: `Reference directe a ${afterDot ? "Lean." : ""}${val} detectee (axiome de confiance compilateur).`,
      });
    } else if (val === "trustCompiler") {
      findings.push({
        code: "KERNEL_BYPASS_TRUST_COMPILER",
        severity: "error",
        line: t.line,
        detail: "Reference directe a Lean.trustCompiler detectee.",
      });
    } else if (val === "sorryAx") {
      findings.push({
        code: "KERNEL_BYPASS_SORRY_AX",
        severity: "error",
        line: t.line,
        detail: "Reference directe a l'axiome sorryAx detectee.",
      });
    } else if (val === "unsafeCast" || val === "unsafeCoerce" || val === "unsafeBaseIO" || val === "unsafeIO") {
      findings.push({
        code: "KERNEL_BYPASS_UNSAFE",
        severity: "error",
        line: t.line,
        detail: `Primitive non sure ${val} detectee.`,
      });
    } else if (val === "addAndCompile" || (afterDot && val === "addDecl")) {
      findings.push({
        code: "KERNEL_BYPASS_RUN_CMD",
        severity: "error",
        line: t.line,
        detail: `Manipulation directe d'environnement noyau (${val}) detectee.`,
      });
    }
    // Also check escaped dotted atomic names like `«Lean.ofReduceBool»` or `«Nat.Prime»`
    if (t.escaped && val.includes(".")) {
      const segs = val.split(".");
      const lastSeg = segs[segs.length - 1];
      if (lastSeg === "ofReduceBool" || lastSeg === "ofReduceNat") {
        findings.push({
          code: "KERNEL_BYPASS_OF_REDUCE_BOOL",
          severity: "error",
          line: t.line,
          detail: `Reference echappee a ${val} detectee.`,
        });
      } else if (lastSeg === "trustCompiler") {
        findings.push({
          code: "KERNEL_BYPASS_TRUST_COMPILER",
          severity: "error",
          line: t.line,
          detail: `Reference echappee a ${val} detectee.`,
        });
      } else if (lastSeg === "sorryAx") {
        findings.push({
          code: "KERNEL_BYPASS_SORRY_AX",
          severity: "error",
          line: t.line,
          detail: `Reference echappee a ${val} detectee.`,
        });
      }
    }

    // --- `set_option` (scanned everywhere, including `set_option ... in` inside expressions) ---
    if (!afterDot && !t.escaped && val === "set_option") {
      analyzeSetOption(tokens, i, findings);
      continue;
    }

    // --- `import` ---
    if (cmdStart && !t.escaped && val === "import") {
      const qn = readQualifiedName(tokens, i + 1);
      if (qn) {
        if (qn.parts[0] === "Lean") {
          findings.push({
            code: "IMPORT_META_MODULE",
            severity: conjecture === "generic" ? "warning" : "error",
            line: t.line,
            detail: `Import de module metaprogrammation ${qn.full} detecte.`,
          });
        } else if ((conjecture === "collatz" || conjecture === "twin_primes") && !STANDARD_IMPORT_ROOTS.has(qn.parts[0])) {
          findings.push({
            code: "UNVERIFIED_NONSTANDARD_IMPORT",
            severity: "error",
            line: t.line,
            detail: `Import local/non standard '${qn.full}' interdit en mode ${conjecture} (peut masquer des axiomes hors fichier).`,
          });
        }
      }
      continue;
    }

    // --- `namespace` usurpation (unwrapping `_root_.`) ---
    if (cmdStart && !t.escaped && val === "namespace") {
      const qn = readQualifiedName(tokens, i + 1);
      if (qn) {
        const effParts = qn.parts[0] === "_root_" && qn.parts.length >= 2 ? qn.parts.slice(1) : qn.parts;
        const rootSeg = effParts[0].split(".")[0];
        if (STANDARD_NAMESPACE_ROOTS.has(rootSeg)) {
          findings.push({
            code: "NAMESPACE_USURPATION",
            severity: "error",
            line: t.line,
            detail: `Usurpation d'espace de noms standard : namespace ${qn.full}.`,
          });
        }
      }
      continue;
    }

    // --- `open` usurpation & renaming/hiding shadowing (scanned everywhere, including `open ... in`) ---
    if (!afterDot && !t.escaped && val === "open") {
      let j = i + 1;
      let isScoped = false;
      if (j < n && tokens[j].kind === "IDENT" && !tokens[j].escaped && tokens[j].value === "scoped") {
        isScoped = true;
        j += 1;
      }
      const openLine = t.line;
      let mode = "names"; // names | hiding | renaming
      while (j < n) {
        const tk = tokens[j];
        if (depths[j] === 0 && tk.line > openLine && isCmdStart(tokens, j, depths, closesAttrBlock)) {
          if (tk.kind === "HASH_CMD" || (tk.kind === "SYMBOL" && tk.value === "@[") || (tk.kind === "IDENT" && !tk.escaped && TOP_LEVEL_CMD_HEADS.has(tk.value))) {
            break;
          }
        }
        if (tk.kind === "IDENT" && !tk.escaped && tk.value === "in") break;
        if (tk.kind === "SYMBOL" && tk.value === ";") break;
        if (tk.kind === "IDENT" && !tk.escaped && tk.value === "hiding") {
          mode = "hiding";
          j += 1;
          continue;
        }
        if (tk.kind === "IDENT" && !tk.escaped && tk.value === "renaming") {
          mode = "renaming";
          j += 1;
          continue;
        }
        if (mode === "names" && tk.kind === "IDENT") {
          const qn = readQualifiedName(tokens, j);
          if (qn) {
            const effParts = qn.parts[0] === "_root_" && qn.parts.length >= 2 ? qn.parts.slice(1) : qn.parts;
            if (!isScoped && effParts.length === 1 && DANGEROUS_OPEN_ROOTS.has(effParts[0])) {
              findings.push({
                code: "OPEN_STANDARD_USURPATION",
                severity: "error",
                line: tk.line,
                detail: `Ouverture directe de racine systeme : open ${qn.full}.`,
              });
            }
            j = qn.endIdx;
            continue;
          }
        } else if (mode === "hiding" && tk.kind === "IDENT") {
          if (CORE_RESERVED_NAMES.has(tk.value) || tk.value === "Collatz") {
            findings.push({
              code: "OPEN_STANDARD_USURPATION",
              severity: "error",
              line: tk.line,
              detail: `Masquage de symbole reserve via open ... hiding ${tk.value}.`,
            });
          }
        } else if (mode === "renaming" && tk.kind === "SYMBOL" && (tk.value === "→" || tk.value === "->")) {
          if (j + 1 < n && tokens[j + 1].kind === "IDENT") {
            const target = readQualifiedName(tokens, j + 1);
            if (target && (DEF_RESERVED_NAMES.has(target.full) || DEF_RESERVED_NAMES.has(target.parts[target.parts.length - 1]))) {
              findings.push({
                code: "RESERVED_NAME_SHADOWING",
                severity: "error",
                line: tokens[j + 1].line,
                detail: `Renommage usurpant un symbole reserve : ... -> ${target.full}.`,
              });
            }
          }
        }
        j += 1;
      }
      continue;
    }

    // --- `export` command shadowing reserved names ---
    if (cmdStart && !t.escaped && val === "export") {
      const stmt = readStatementSliceUntilNextCmd(tokens, i, depths, closesAttrBlock);
      for (const st of stmt) {
        if (st.kind === "IDENT" && (DEF_RESERVED_NAMES.has(st.value))) {
          // Only inside `(` ... `)` list of exported names
          const openParenIdx = stmt.findIndex((x) => x.kind === "SYMBOL" && x.value === "(");
          const pos = stmt.indexOf(st);
          if (openParenIdx !== -1 && pos > openParenIdx) {
            findings.push({
              code: "RESERVED_NAME_SHADOWING",
              severity: "error",
              line: st.line,
              detail: `Re-export usurpant un symbole reserve : export ... (${st.value}).`,
            });
          }
        }
      }
      continue;
    }

    // --- Declaration shadowing reserved names (`def`, `abbrev`, `structure`, `class`, `inductive`, `opaque`, `axiom`, `constant`, `theorem`, `lemma`) ---
    if (
      cmdStart &&
      !t.escaped &&
      ["def", "abbrev", "structure", "class", "inductive", "opaque", "axiom", "constant", "theorem", "lemma"].includes(val)
    ) {
      const qn = readQualifiedName(tokens, i + 1);
      if (qn) {
        const isTheoremLike = val === "theorem" || val === "lemma";
        const reservedSet = isTheoremLike ? CORE_RESERVED_NAMES : DEF_RESERVED_NAMES;
        const lastPart = qn.parts[qn.parts.length - 1];
        // Declaration shadowing reserved names (`def`, `abbrev`, ...)
        // Note: in pure-Init files without `import Mathlib`, an exact canonical top-level `def Nat.Prime`
        // is evaluated after declaration extraction (warning if exact canonical, error otherwise).
        const isPureInitNatPrimeCandidate =
          !hasMathlibImport &&
          val === "def" &&
          qn.full === "Nat.Prime" &&
          !tokens[i + 1].escaped &&
          !(i + 3 < n && tokens[i + 3].escaped);
        if ((reservedSet.has(qn.full) || reservedSet.has(lastPart)) && !isPureInitNatPrimeCandidate) {
          findings.push({
            code: "RESERVED_NAME_SHADOWING",
            severity: "error",
            line: tokens[i + 1].line,
            detail: `Redefinition/shadowing du symbole reserve '${qn.full}' par ${val}.`,
          });
        }
      }
      // Also check if an earlier `@[instance]` / `@[default_instance]` attaches to this def
      if (pendingAttrInfo && pendingAttrInfo.hasInstanceAttr && (val === "def" || val === "abbrev")) {
        const stmt = readStatementSliceUntilNextCmd(tokens, i, depths, closesAttrBlock);
        checkDecidableInstanceTokens(stmt, t.line, pendingAttrInfo.isLocalOrScoped, conjecture, findings);
        pendingAttrInfo = null;
      }
      continue;
    }

    // --- `instance` (local/scoped Decidable & global Decidable override) ---
    if (cmdStart && !t.escaped && val === "instance") {
      let isLocalOrScoped = false;
      let k = i - 1;
      while (k >= 0 && tokens[k].kind === "IDENT" && !tokens[k].escaped && DECL_MODIFIERS.has(tokens[k].value)) {
        if (tokens[k].value === "local" || tokens[k].value === "scoped") {
          isLocalOrScoped = true;
        }
        k -= 1;
      }
      if (pendingAttrInfo && pendingAttrInfo.isLocalOrScoped) {
        isLocalOrScoped = true;
      }
      pendingAttrInfo = null;
      const stmt = readStatementSliceUntilNextCmd(tokens, i, depths, closesAttrBlock);
      checkDecidableInstanceTokens(stmt, t.line, isLocalOrScoped, conjecture, findings);
      continue;
    }

    // --- `include` ---
    if (cmdStart && !t.escaped && val === "include") {
      if (i + 1 < n && tokens[i + 1].kind === "IDENT") {
        findings.push({
          code: "HIDDEN_EXTERNAL_HYPOTHESIS",
          severity: "error",
          line: t.line,
          detail: "Directive include detectee : injection forcee d'hypotheses de section dans les theoremes.",
        });
      }
      continue;
    }

    // --- `variable` ---
    if (cmdStart && !t.escaped && val === "variable") {
      if (conjecture === "collatz" || conjecture === "twin_primes") {
        findings.push({
          code: "HIDDEN_EXTERNAL_HYPOTHESIS",
          severity: "error",
          line: t.line,
          detail: "Declaration variable (...) detectee : injection possible d'hypotheses implicites.",
        });
      } else {
        // Generic mode: inspect binders of `variable`
        const stmt = readStatementSliceUntilNextCmd(tokens, i, depths, closesAttrBlock);
        const groups = extractBinderGroupsFromTokens(stmt);
        const allSafe = groups.length > 0 && groups.every((g) => isPureTypeOrAlgebraicVarBinder(g));
        if (allSafe) {
          findings.push({
            code: "IMPLICIT_VARIABLE_SCOPE",
            severity: "warning",
            line: t.line,
            detail: "Declaration variable de type/typeclass en portee de section.",
          });
        } else {
          findings.push({
            code: "HIDDEN_EXTERNAL_HYPOTHESIS",
            severity: "error",
            line: t.line,
            detail: "Declaration variable (...) non-univers detectee : injection potentielle d'hypotheses implicites.",
          });
        }
      }
      continue;
    }
  }
  return { deferredLocalInstances, hasMathlibImport };
}

function checkDecidableInstanceTokens(stmtTokens, line, isLocalOrScoped, conjecture, findings) {
  // Slice header before `:=` or `where` at depth 0
  const header = [];
  let depth = 0;
  const opens = new Set(["(", "{", "[", "@[", "{{", "⦃", "⟨"]);
  const closes = new Set([")", "}", "]", "}}", "⦄", "⟩"]);
  for (const tk of stmtTokens) {
    if (depth === 0 && ((tk.kind === "SYMBOL" && tk.value === ":=") || (tk.kind === "IDENT" && !tk.escaped && tk.value === "where"))) {
      break;
    }
    if (tk.kind === "SYMBOL" && opens.has(tk.value)) depth += 1;
    else if (tk.kind === "SYMBOL" && closes.has(tk.value) && depth > 0) depth -= 1;
    header.push(tk);
  }
  const colonIdx = findTopLevelColonTokens(header);
  const typePart = colonIdx !== -1 ? header.slice(colonIdx + 1) : header;

  // Check core scalar typeclass poisoning (`BEq Nat`, `LE Nat`, `HDiv Nat Nat Nat`, `OfNat ℕ ...`, etc.)
  const coreIdx = typePart.findIndex((tk) => tk.kind === "IDENT" && CORE_POISONABLE_CLASSES.has(tk.value));
  if (coreIdx !== -1) {
    const afterCore = typePart.slice(coreIdx + 1);
    const touchesStdScalar = afterCore.some((tk) => tk.kind === "IDENT" && STANDARD_SCALAR_TYPES.has(tk.value));
    if (touchesStdScalar) {
      findings.push({
        code: "CORE_TYPECLASS_POISONING",
        severity: "error",
        line,
        detail: `Surcharge d'instance fondamentale '${typePart[coreIdx].value}' sur un type standard detectee.`,
      });
      return;
    }
  }

  const decIdx = typePart.findIndex((tk) => tk.kind === "IDENT" && DECIDABLE_CLASS_NAMES.has(tk.value));
  if (decIdx === -1) return;

  if (isLocalOrScoped) {
    findings.push({
      code: "LOCAL_DECIDABLE_INSTANCE",
      severity: "error",
      line,
      detail: `Instance locale/scoped de ${typePart[decIdx].value} detectee (risque de court-circuit de decision).`,
    });
    return;
  }

  // Global Decidable instance: always error in collatz/twin_primes; in generic, error if targeting standard/polymorphic type
  if (conjecture === "collatz" || conjecture === "twin_primes") {
    findings.push({
      code: "DECIDABLE_INSTANCE_OVERRIDE",
      severity: "error",
      line,
      detail: `Instance custom de ${typePart[decIdx].value} interdite en mode ${conjecture}.`,
    });
    return;
  }

  // In generic mode, inspect the target of `Decidable <target>`
  const afterDec = typePart.slice(decIdx + 1);
  const unwrapped = stripOuterParensTokens(afterDec);
  if (unwrapped.length === 0) return;
  // Bare polymorphic single-lowercase variable (e.g. `Decidable p`) or standard target (`Nat`, `Prime`, `False`, `True`, `Eq`)
  if (unwrapped.length === 1 && unwrapped[0].kind === "IDENT") {
    const tgt = unwrapped[0].value;
    if (STANDARD_DECIDABLE_TARGETS.has(tgt) || /^[a-z][A-Za-z0-9_']*$/.test(tgt)) {
      findings.push({
        code: "DECIDABLE_INSTANCE_OVERRIDE",
        severity: "error",
        line,
        detail: `Surcharge globale de ${typePart[decIdx].value} sur cible standard/polymorphe '${tgt}'.`,
      });
    }
  } else {
    const qn = readQualifiedName(unwrapped, 0);
    if (qn && (STANDARD_DECIDABLE_TARGETS.has(qn.full) || STANDARD_DECIDABLE_TARGETS.has(qn.parts[0]))) {
      findings.push({
        code: "DECIDABLE_INSTANCE_OVERRIDE",
        severity: "error",
        line,
        detail: `Surcharge globale de ${typePart[decIdx].value} sur cible standard '${qn.full}'.`,
      });
    }
  }
}

// --- Theorem / Lemma / Def Extraction ---

function findTopLevelColonTokens(toks) {
  let depth = 0;
  const opens = new Set(["(", "{", "[", "@[", "{{", "⦃", "⟨"]);
  const closes = new Set([")", "}", "]", "}}", "⦄", "⟩"]);
  for (let i = 0; i < toks.length; i += 1) {
    const t = toks[i];
    if (depth === 0 && t.kind === "SYMBOL" && t.value === ":") {
      return i;
    }
    if (t.kind === "SYMBOL" && opens.has(t.value)) depth += 1;
    else if (t.kind === "SYMBOL" && closes.has(t.value) && depth > 0) depth -= 1;
  }
  return -1;
}

function tokensToCanonicalText(toks) {
  if (toks.length === 0) return "";
  let out = "";
  for (let i = 0; i < toks.length; i += 1) {
    const t = toks[i];
    const txt = t.kind === "IDENT" ? t.value : t.text;
    if (i > 0) {
      const prev = toks[i - 1];
      const noGap =
        (prev.kind === "SYMBOL" && (prev.value === "(" || prev.value === "{" || prev.value === "[" || prev.value === "." || prev.value === "⦃" || prev.value === "{{")) ||
        (t.kind === "SYMBOL" && (t.value === ")" || t.value === "}" || t.value === "]" || t.value === "." || t.value === "," || t.value === "⦄" || t.value === "}}"));
      if (!noGap) out += " ";
    }
    out += txt;
  }
  return out.trim();
}

function stripOuterParensTokens(toks) {
  let cur = toks;
  while (cur.length >= 2 && cur[0].kind === "SYMBOL" && cur[0].value === "(" && cur[cur.length - 1].kind === "SYMBOL" && cur[cur.length - 1].value === ")") {
    // Check if cur[0] matches cur[cur.length - 1]
    let depth = 0;
    let matchesEnd = true;
    for (let i = 0; i < cur.length; i += 1) {
      if (cur[i].kind === "SYMBOL" && cur[i].value === "(") depth += 1;
      else if (cur[i].kind === "SYMBOL" && cur[i].value === ")") {
        depth -= 1;
        if (depth === 0 && i < cur.length - 1) {
          matchesEnd = false;
          break;
        }
      }
    }
    if (matchesEnd && depth === 0) {
      cur = cur.slice(1, cur.length - 1);
    } else {
      break;
    }
  }
  return cur;
}

function extractBinderGroupsFromTokens(toks) {
  const groups = [];
  const openToClose = new Map([
    ["(", ")"], ["{", "}"], ["[", "]"], ["{{", "}}"], ["⦃", "⦄"],
  ]);
  let i = 0;
  while (i < toks.length) {
    const t = toks[i];
    if (t.kind === "SYMBOL" && openToClose.has(t.value)) {
      const closeIdx = findMatchingBracket(toks, i);
      if (closeIdx !== -1) {
        groups.push({
          kind: t.value,
          tokens: toks.slice(i + 1, closeIdx),
          line: t.line,
        });
        i = closeIdx + 1;
        continue;
      }
    }
    if (t.kind === "IDENT") {
      // Bare unannotated binder(s) before `:` or next group
      const bare = [];
      const startLine = t.line;
      while (i < toks.length && toks[i].kind === "IDENT") {
        bare.push(toks[i]);
        i += 1;
      }
      groups.push({ kind: "bare", tokens: bare, line: startLine });
      continue;
    }
    i += 1;
  }
  return groups;
}

function extractDeclarations(tokens) {
  const { depths, closesAttrBlock } = computeDepthAndAttrEnd(tokens);
  const theorems = [];
  const defs = new Map();
  const defsByShort = new Map();
  const defsList = [];
  const n = tokens.length;

  for (let i = 0; i < n; i += 1) {
    const t = tokens[i];
    if (t.kind !== "IDENT" || t.escaped) continue;
    if (!isCmdStart(tokens, i, depths, closesAttrBlock)) continue;

    const kind = t.value;
    if (kind !== "theorem" && kind !== "lemma" && kind !== "def" && kind !== "abbrev") continue;

    let isPrivate = false;
    let m = i - 1;
    while (m >= 0 && tokens[m].kind === "IDENT" && !tokens[m].escaped && DECL_MODIFIERS.has(tokens[m].value)) {
      if (tokens[m].value === "private") isPrivate = true;
      m -= 1;
    }

    const qn = readQualifiedName(tokens, i + 1);
    if (!qn) continue;

    const name = qn.full;
    let isEscapedName = false;
    for (let p = i + 1; p < qn.endIdx; p += 2) {
      if (tokens[p].escaped) isEscapedName = true;
    }
    const declLine = t.line;
    let cursor = qn.endIdx;

    // Skip optional universe parameters `.{u, v}`
    if (
      cursor + 1 < n &&
      tokens[cursor].kind === "SYMBOL" &&
      tokens[cursor].value === "." &&
      tokens[cursor + 1].kind === "SYMBOL" &&
      tokens[cursor + 1].value === "{"
    ) {
      const uClose = findMatchingBracket(tokens, cursor + 1);
      if (uClose !== -1) cursor = uClose + 1;
    }

    // Find end of signature (`:=`, `where`, equation-compiler `|` after `:`, or next top-level command)
    // Track `let` bindings inside signatures so `let x := e; body := by` does not truncate at `let`'s `:=`.
    let sigEnd = cursor;
    let depth = 0;
    let seenColon = false;
    let pendingLetAssign = 0;
    const opens = new Set(["(", "{", "[", "@[", "{{", "⦃", "⟨"]);
    const closes = new Set([")", "}", "]", "}}", "⦄", "⟩"]);
    let bodyStart = -1;

    while (sigEnd < n) {
      const tk = tokens[sigEnd];
      if (depth === 0) {
        if (tk.kind === "SYMBOL" && tk.value === ":") {
          seenColon = true;
        } else if (seenColon && tk.kind === "IDENT" && !tk.escaped && tk.value === "let") {
          pendingLetAssign += 1;
        } else if (tk.kind === "SYMBOL" && tk.value === ":=") {
          if (pendingLetAssign > 0) {
            pendingLetAssign -= 1;
          } else {
            bodyStart = sigEnd + 1;
            break;
          }
        } else if (tk.kind === "IDENT" && !tk.escaped && tk.value === "where") {
          bodyStart = sigEnd + 1;
          break;
        } else if (seenColon && tk.kind === "SYMBOL" && tk.value === "|" && sigEnd > cursor && tokens[sigEnd - 1].line < tk.line) {
          bodyStart = sigEnd;
          break;
        } else if (
          sigEnd > cursor &&
          isCmdStart(tokens, sigEnd, depths, closesAttrBlock) &&
          (tk.kind === "HASH_CMD" ||
            (tk.kind === "SYMBOL" && tk.value === "@[") ||
            (tk.kind === "IDENT" && !tk.escaped && TOP_LEVEL_CMD_HEADS.has(tk.value)))
        ) {
          break;
        }
      }
      if (tk.kind === "SYMBOL" && opens.has(tk.value)) depth += 1;
      else if (tk.kind === "SYMBOL" && closes.has(tk.value) && depth > 0) depth -= 1;
      sigEnd += 1;
    }

    const headerTokens = tokens.slice(cursor, sigEnd);
    const colonIdx = findTopLevelColonTokens(headerTokens);
    const bindersTokens = colonIdx !== -1 ? headerTokens.slice(0, colonIdx) : [];
    const typeTokens = colonIdx !== -1 ? headerTokens.slice(colonIdx + 1) : headerTokens;

    if (kind === "theorem" || kind === "lemma") {
      theorems.push({
        kind,
        name,
        isPrivate,
        line: declLine,
        bindersTokens,
        typeTokens,
        headerTokens,
      });
    } else {
      // Extract body slice until next top-level command
      let bodyTokens = [];
      if (bodyStart !== -1) {
        let bEnd = bodyStart;
        while (bEnd < n) {
          const btk = tokens[bEnd];
          if (
            bEnd > bodyStart &&
            depths[bEnd] === 0 &&
            isCmdStart(tokens, bEnd, depths, closesAttrBlock) &&
            (btk.kind === "HASH_CMD" ||
              (btk.kind === "SYMBOL" && btk.value === "@[") ||
              (btk.kind === "IDENT" && !btk.escaped && TOP_LEVEL_CMD_HEADS.has(btk.value)))
          ) {
            break;
          }
          bEnd += 1;
        }
        bodyTokens = tokens.slice(bodyStart, bEnd);
      }
      const shortName = qn.parts[qn.parts.length - 1];
      const entry = { kind, name, shortName, isPrivate, isEscapedName, line: declLine, bindersTokens, typeTokens, bodyTokens };
      // Latest definition overrides earlier ones (matching nested-namespace shadowing)
      defs.set(name, entry);
      defs.set(shortName, entry);
      if (!defsByShort.has(shortName)) defsByShort.set(shortName, []);
      defsByShort.get(shortName).push(entry);
      defsList.push(entry);
    }
  }

  return { theorems, defs, defsByShort, defsList };
}

function isCanonicalPureInitNatPrime(defEntry) {
  if (defEntry.kind !== "def" || defEntry.name !== "Nat.Prime" || defEntry.isEscapedName) return false;
  const groups = extractBinderGroupsFromTokens(defEntry.bindersTokens);
  if (groups.length !== 1 || groups[0].kind !== "(") return false;
  const cIdx = findTopLevelColonTokens(groups[0].tokens);
  if (cIdx !== 1 || groups[0].tokens[0].kind !== "IDENT") return false;
  const pVar = groups[0].tokens[0].value;
  const pType = tokensToCanonicalText(groups[0].tokens.slice(2));
  if (pType !== "Nat" && pType !== "ℕ") return false;
  const retType = tokensToCanonicalText(defEntry.typeTokens);
  if (retType !== "Prop") return false;
  const bodyCanon = tokensToCanonicalText(defEntry.bodyTokens).replace(/\s+/g, " ");
  // Accept ONLY the exact textbook trial-division definition (Unicode or ASCII), with zero extra guards!
  const esc = pVar.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const canonRe = new RegExp(
    `^2\\s*(?:≤|<=)\\s*${esc}\\s*(?:∧|/\\\\)\\s*(?:∀|forall)\\s+([A-Za-z_][A-Za-z0-9_']*)\\s*(?::\\s*(?:Nat|ℕ))?\\s*,\\s*2\\s*(?:≤|<=)\\s*\\1\\s*(?:→|->)\\s*\\1\\s*<\\s*${esc}\\s*(?:→|->)\\s*(?:${esc}\\s*%\\s*\\1\\s*(?:≠|!=)\\s*0|(?:¬|Not)\\s*\\(?\\s*${esc}\\s*%\\s*\\1\\s*=\\s*0\\s*\\)?)$`,
  );
  return canonRe.test(bodyCanon);
}

function validatePureInitNatPrimeDefs(defsList, hasMathlibImport, findings) {
  if (hasMathlibImport) return;
  for (const d of defsList) {
    if (d.kind === "def" && d.name === "Nat.Prime" && !d.isEscapedName) {
      if (isCanonicalPureInitNatPrime(d)) {
        findings.push({
          code: "PURE_INIT_NAT_PRIME_DEF",
          severity: "warning",
          line: d.line,
          detail: "Definition locale canonique de Nat.Prime en mode Init pur (sans Mathlib).",
        });
      } else {
        findings.push({
          code: "RESERVED_NAME_SHADOWING",
          severity: "error",
          line: d.line,
          detail: "Definition locale non canonique/piegee de Nat.Prime detectee.",
        });
      }
    }
  }
}

// --- Binder Reserved-Name Shadowing Check ---

function checkTheoremBinderShadowing(theorems, findings) {
  for (const thm of theorems) {
    const groups = extractBinderGroupsFromTokens(thm.bindersTokens);
    for (const g of groups) {
      if (g.kind === "[") continue;
      const colonIdx = findTopLevelColonTokens(g.tokens);
      const varTokens = colonIdx !== -1 ? g.tokens.slice(0, colonIdx) : g.tokens;
      for (const vt of varTokens) {
        if (vt.kind === "IDENT" && BINDER_RESERVED_NAMES.has(vt.value)) {
          findings.push({
            code: "RESERVED_NAME_SHADOWING",
            severity: "error",
            line: vt.line || thm.line,
            detail: `Parametre de signature '${vt.value}' masque un symbole reserve dans ${thm.name}.`,
          });
        }
      }
    }
    // Also detect `let <Reserved> :=` inside theorem signature
    for (let i = 0; i + 1 < thm.typeTokens.length; i += 1) {
      if (thm.typeTokens[i].kind === "IDENT" && !thm.typeTokens[i].escaped && thm.typeTokens[i].value === "let") {
        const nxt = thm.typeTokens[i + 1];
        if (nxt.kind === "IDENT" && BINDER_RESERVED_NAMES.has(nxt.value)) {
          findings.push({
            code: "RESERVED_NAME_SHADOWING",
            severity: "error",
            line: nxt.line || thm.line,
            detail: `Liaison let '${nxt.value}' masque un symbole reserve dans la signature de ${thm.name}.`,
          });
        }
      }
    }
  }
}

function checkDeferredLocalInstances(deferredList, defsMap, conjecture, findings) {
  for (const item of deferredList) {
    const defEntry = defsMap.get(item.name) ?? defsMap.get(item.shortName);
    if (defEntry) {
      const hasCoreClass = defEntry.typeTokens.some((t) => t.kind === "IDENT" && CORE_POISONABLE_CLASSES.has(t.value));
      if (hasCoreClass) {
        checkDecidableInstanceTokens(
          [...defEntry.bindersTokens, { kind: "SYMBOL", text: ":", value: ":", line: item.line, escaped: false, spaceBefore: true }, ...defEntry.typeTokens],
          item.line,
          item.isLocalOrScoped,
          conjecture,
          findings,
        );
      }
    }
    const nameLooksDec = DECIDABLE_CLASS_NAMES.has(item.shortName) || /decidable/i.test(item.name);
    const typeLooksDec = defEntry
      ? defEntry.typeTokens.some((t) => t.kind === "IDENT" && DECIDABLE_CLASS_NAMES.has(t.value))
      : false;
    if (!nameLooksDec && !typeLooksDec) continue;
    if (item.isLocalOrScoped) {
      findings.push({
        code: "LOCAL_DECIDABLE_INSTANCE",
        severity: "error",
        line: item.line,
        detail: `Attribut [local/scoped instance] sur la definition Decidable '${item.name}' detecte.`,
      });
    } else if (conjecture === "collatz" || conjecture === "twin_primes") {
      findings.push({
        code: "DECIDABLE_INSTANCE_OVERRIDE",
        severity: "error",
        line: item.line,
        detail: `Attribut [instance] sur la definition Decidable '${item.name}' interdit en mode ${conjecture}.`,
      });
    } else if (defEntry) {
      checkDecidableInstanceTokens(
        [...defEntry.bindersTokens, { kind: "SYMBOL", text: ":", value: ":", line: item.line, escaped: false, spaceBefore: true }, ...defEntry.typeTokens],
        item.line,
        false,
        conjecture,
        findings,
      );
    }
  }
}

// --- Statement Fidelity (`collatz` & `twin_primes`) ---

const STRICT_SIMPLE_NAT_BOUND_RE =
  /^(?:[A-Za-z_][A-Za-z0-9_']*\s*(?:≥|>=)\s*1|1\s*(?:≤|<=)\s*[A-Za-z_][A-Za-z0-9_']*|[A-Za-z_][A-Za-z0-9_']*\s*>\s*0|0\s*<\s*[A-Za-z_][A-Za-z0-9_']*|[A-Za-z_][A-Za-z0-9_']*\s*(?:≠|!=)\s*0|0\s*(?:≠|!=)\s*[A-Za-z_][A-Za-z0-9_']*)$/;

const NAT_TYPE_RE = /^(?:Nat|ℕ|PNat|ℕ\+)$/;
const STRICT_NAT_TYPE_RE = /^(?:Nat|ℕ)$/;

function extractSimpleNatBoundVar(boundText) {
  const m1 = boundText.match(/^([A-Za-z_][A-Za-z0-9_']*)\s*(?:≥|>=)\s*1$/);
  if (m1) return m1[1];
  const m2 = boundText.match(/^1\s*(?:≤|<=)\s*([A-Za-z_][A-Za-z0-9_']*)$/);
  if (m2) return m2[1];
  const m3 = boundText.match(/^([A-Za-z_][A-Za-z0-9_']*)\s*>\s*0$/);
  if (m3) return m3[1];
  const m4 = boundText.match(/^0\s*<\s*([A-Za-z_][A-Za-z0-9_']*)$/);
  if (m4) return m4[1];
  const m5 = boundText.match(/^([A-Za-z_][A-Za-z0-9_']*)\s*(?:≠|!=)\s*0$/);
  if (m5) return m5[1];
  const m6 = boundText.match(/^0\s*(?:≠|!=)\s*([A-Za-z_][A-Za-z0-9_']*)$/);
  if (m6) return m6[1];
  return null;
}

function isAllowedBinderForConjecture(group, conjecture, boundNatVars = null) {
  if (group.kind !== "(" && group.kind !== "{") {
    return false;
  }
  const colonIdx = findTopLevelColonTokens(group.tokens);
  if (colonIdx === -1) {
    if (conjecture === "collatz") {
      // Allow standard Mathlib binder-bound syntax `∀ n ≥ 1, ...`, `∀ n > 0, ...`, `∀ n ≠ 0, ...`
      const wholeText = tokensToCanonicalText(stripOuterParensTokens(group.tokens)).replace(/\s+/g, " ");
      return STRICT_SIMPLE_NAT_BOUND_RE.test(wholeText);
    }
    return false;
  }
  const typeText = tokensToCanonicalText(stripOuterParensTokens(group.tokens.slice(colonIdx + 1))).replace(/\s+/g, " ");
  if (conjecture === "collatz") {
    if (NAT_TYPE_RE.test(typeText)) return true;
    const bVar = extractSimpleNatBoundVar(typeText);
    if (bVar !== null) {
      return boundNatVars === null || boundNatVars.has(bVar);
    }
    return false;
  }
  if (conjecture === "twin_primes") {
    return STRICT_NAT_TYPE_RE.test(typeText);
  }
  return false;
}

function splitOuterForallTokens(toks) {
  const cur = stripOuterParensTokens(toks);
  if (cur.length === 0) return null;
  if (!(cur[0].value === "∀" || (cur[0].kind === "IDENT" && !cur[0].escaped && cur[0].value === "forall"))) {
    return null;
  }
  let depth = 0;
  const opens = new Set(["(", "{", "[", "@[", "{{", "⦃", "⟨"]);
  const closes = new Set([")", "}", "]", "}}", "⦄", "⟩"]);
  for (let i = 1; i < cur.length; i += 1) {
    const t = cur[i];
    if (depth === 0 && t.kind === "SYMBOL" && t.value === ",") {
      return {
        bindersTokens: cur.slice(1, i),
        bodyTokens: cur.slice(i + 1),
      };
    }
    if (t.kind === "SYMBOL" && opens.has(t.value)) depth += 1;
    else if (t.kind === "SYMBOL" && closes.has(t.value) && depth > 0) depth -= 1;
  }
  return null;
}

function splitFirstTopLevelArrowTokens(toks) {
  const cur = stripOuterParensTokens(toks);
  let depth = 0;
  const opens = new Set(["(", "{", "[", "@[", "{{", "⦃", "⟨"]);
  const closes = new Set([")", "}", "]", "}}", "⦄", "⟩"]);
  for (let i = 0; i < cur.length; i += 1) {
    const t = cur[i];
    if (depth === 0) {
      if (t.value === "∃" || (t.kind === "IDENT" && !t.escaped && t.value === "exists")) {
        return null;
      }
      if (t.kind === "SYMBOL" && (t.value === "→" || t.value === "->")) {
        return {
          antecedentTokens: cur.slice(0, i),
          consequentTokens: cur.slice(i + 1),
        };
      }
    }
    if (t.kind === "SYMBOL" && opens.has(t.value)) depth += 1;
    else if (t.kind === "SYMBOL" && closes.has(t.value) && depth > 0) depth -= 1;
  }
  return null;
}

function inspectTypePrefixForHiddenHypotheses(typeTokens, conjecture, theoremLine, findings, initialBoundNatVars = new Set()) {
  let cursor = stripOuterParensTokens(typeTokens);
  const universalVars = [];
  const boundNatVars = new Set(initialBoundNatVars);
  const antecedentTexts = new Set();
  let safety = 0;

  while (cursor.length > 0 && safety < 32) {
    safety += 1;
    cursor = stripOuterParensTokens(cursor);
    const forallSplit = splitOuterForallTokens(cursor);
    if (forallSplit) {
      const bToks = forallSplit.bindersTokens;
      const hasBracketGroup = bToks.some((t) => t.kind === "SYMBOL" && ["(", "{", "[", "{{", "⦃"].includes(t.value));
      if (hasBracketGroup) {
        const groups = extractBinderGroupsFromTokens(bToks);
        for (const group of groups) {
          if (!isAllowedBinderForConjecture(group, conjecture, boundNatVars)) {
            findings.push({
              code: "HIDDEN_EXTERNAL_HYPOTHESIS",
              severity: "error",
              line: theoremLine,
              detail: `Parametre externe non standard detecte dans le quantificateur de signature : ${tokensToCanonicalText(group.tokens)}.`,
            });
          } else {
            const cIdx = findTopLevelColonTokens(group.tokens);
            if (cIdx === -1) {
              const firstId = group.tokens.find((vt) => vt.kind === "IDENT");
              if (firstId) {
                universalVars.push(firstId.value);
                boundNatVars.add(firstId.value);
              }
              antecedentTexts.add(tokensToCanonicalText(stripOuterParensTokens(group.tokens)));
            } else {
              const tTxt = tokensToCanonicalText(stripOuterParensTokens(group.tokens.slice(cIdx + 1))).replace(/\s+/g, " ");
              if (NAT_TYPE_RE.test(tTxt)) {
                for (const vt of group.tokens.slice(0, cIdx)) {
                  if (vt.kind === "IDENT") {
                    universalVars.push(vt.value);
                    boundNatVars.add(vt.value);
                  }
                }
              } else {
                antecedentTexts.add(tTxt);
              }
            }
          }
        }
      } else {
        const fakeGroup = { kind: "(", tokens: bToks, line: theoremLine };
        if (!isAllowedBinderForConjecture(fakeGroup, conjecture, boundNatVars)) {
          findings.push({
            code: "HIDDEN_EXTERNAL_HYPOTHESIS",
            severity: "error",
            line: theoremLine,
            detail: `Parametre externe non standard detecte dans le quantificateur de signature : ${tokensToCanonicalText(bToks)}.`,
          });
        } else {
          const cIdx = findTopLevelColonTokens(bToks);
          if (cIdx === -1) {
            const firstId = bToks.find((vt) => vt.kind === "IDENT");
            if (firstId) {
              universalVars.push(firstId.value);
              boundNatVars.add(firstId.value);
            }
            antecedentTexts.add(tokensToCanonicalText(stripOuterParensTokens(bToks)));
          } else {
            const tTxt = tokensToCanonicalText(stripOuterParensTokens(bToks.slice(cIdx + 1))).replace(/\s+/g, " ");
            if (NAT_TYPE_RE.test(tTxt)) {
              for (const vt of bToks.slice(0, cIdx)) {
                if (vt.kind === "IDENT") {
                  universalVars.push(vt.value);
                  boundNatVars.add(vt.value);
                }
              }
            } else {
              antecedentTexts.add(tTxt);
            }
          }
        }
      }
      cursor = forallSplit.bodyTokens;
      continue;
    }

    const arrowSplit = splitFirstTopLevelArrowTokens(cursor);
    if (arrowSplit) {
      const antClean = tokensToCanonicalText(stripOuterParensTokens(arrowSplit.antecedentTokens)).replace(/\s+/g, " ");
      antecedentTexts.add(antClean);
      const bVar = extractSimpleNatBoundVar(antClean);
      const allowedAntecedent = conjecture === "collatz" && bVar !== null && boundNatVars.has(bVar);
      if (!allowedAntecedent) {
        findings.push({
          code: "HIDDEN_EXTERNAL_HYPOTHESIS",
          severity: "error",
          line: theoremLine,
          detail: `Hypothese conditionnelle externe detectee en antecedente de signature : ${antClean}.`,
        });
      }
      cursor = arrowSplit.consequentTokens;
      continue;
    }

    break;
  }

  return { coreConclusionTokens: stripOuterParensTokens(cursor), universalVars, antecedentTexts };
}

function extractExistentialParts(toks) {
  const cur = stripOuterParensTokens(toks);
  if (cur.length === 0) return null;
  if (!(cur[0].value === "∃" || (cur[0].kind === "IDENT" && !cur[0].escaped && cur[0].value === "exists"))) {
    return null;
  }
  let depth = 0;
  const opens = new Set(["(", "{", "[", "@[", "{{", "⦃", "⟨"]);
  const closes = new Set([")", "}", "]", "}}", "⦄", "⟩"]);
  for (let i = 1; i < cur.length; i += 1) {
    const t = cur[i];
    if (depth === 0 && t.kind === "SYMBOL" && t.value === ",") {
      const bindersSlice = cur.slice(1, i);
      const vars = [];
      const hasBr = bindersSlice.some((x) => x.kind === "SYMBOL" && ["(", "{", "[", "{{", "⦃"].includes(x.value));
      if (hasBr) {
        for (const g of extractBinderGroupsFromTokens(bindersSlice)) {
          const cIdx = findTopLevelColonTokens(g.tokens);
          const vSlice = cIdx !== -1 ? g.tokens.slice(0, cIdx) : g.tokens;
          for (const vt of vSlice) {
            if (vt.kind === "IDENT") vars.push(vt.value);
          }
        }
      } else {
        const cIdx = findTopLevelColonTokens(bindersSlice);
        const vSlice = cIdx !== -1 ? bindersSlice.slice(0, cIdx) : bindersSlice;
        for (const vt of vSlice) {
          if (vt.kind === "IDENT") {
            vars.push(vt.value);
          } else if (vt.kind === "SYMBOL" && ["≥", ">=", ">", "≤", "<=", "<", "≠", "!="].includes(vt.value)) {
            break;
          }
        }
      }
      return { vars, bindersSlice, bodyTokens: stripOuterParensTokens(cur.slice(i + 1)) };
    }
    if (t.kind === "SYMBOL" && opens.has(t.value)) depth += 1;
    else if (t.kind === "SYMBOL" && closes.has(t.value) && depth > 0) depth -= 1;
  }
  return null;
}

function isTrivialPropExpr(toks, trivialAliasSet = new Set(), antecedentTexts = new Set()) {
  const cur = stripOuterParensTokens(toks);
  if (cur.length === 0) return false;
  const curCanon = tokensToCanonicalText(cur).replace(/\s+/g, " ");
  if (antecedentTexts.size > 0 && antecedentTexts.has(curCanon)) return true;
  // Unwrap leading `let x [: T] := val ; body` or newline-separated body
  if (cur[0].kind === "IDENT" && !cur[0].escaped && cur[0].value === "let" && cur.length >= 4) {
    const varName = cur[1].kind === "IDENT" ? cur[1].value : null;
    const assignIdx = cur.findIndex((t) => t.kind === "SYMBOL" && t.value === ":=");
    if (assignIdx !== -1) {
      let sepIdx = -1;
      let d = 0;
      const opensL = new Set(["(", "{", "[", "@[", "{{", "⦃", "⟨"]);
      const closesL = new Set([")", "}", "]", "}}", "⦄", "⟩"]);
      for (let k = assignIdx + 1; k < cur.length; k += 1) {
        if (d === 0 && cur[k].kind === "SYMBOL" && cur[k].value === ";") {
          sepIdx = k;
          break;
        }
        if (d === 0 && k > assignIdx + 1 && cur[k].line > cur[k - 1].line) {
          sepIdx = k - 1;
          break;
        }
        if (cur[k].kind === "SYMBOL" && opensL.has(cur[k].value)) d += 1;
        else if (cur[k].kind === "SYMBOL" && closesL.has(cur[k].value) && d > 0) d -= 1;
      }
      if (sepIdx !== -1) {
        const rhsSlice = cur[sepIdx].value === ";" ? cur.slice(assignIdx + 1, sepIdx) : cur.slice(assignIdx + 1, sepIdx + 1);
        const bodySlice = cur.slice(sepIdx + 1);
        const nextAliases = new Set(trivialAliasSet);
        if (varName && isTrivialDefBody(rhsSlice)) nextAliases.add(varName);
        if (bodySlice.length > 0) return isTrivialPropExpr(bodySlice, nextAliases, antecedentTexts);
      }
    }
  }
  // Literally `True` or a `let`-bound trivial alias
  if (cur.length === 1 && cur[0].kind === "IDENT" && (cur[0].value === "True" || trivialAliasSet.has(cur[0].value))) {
    return true;
  }
  // Set-builder predicate inside `Set.Infinite {p | <pred>}` or `{p | <pred>}.Infinite`
  for (let i = 0; i < cur.length; i += 1) {
    if (cur[i].kind === "SYMBOL" && cur[i].value === "{") {
      const closeB = findMatchingBracket(cur, i);
      if (closeB !== -1) {
        const inner = cur.slice(i + 1, closeB);
        const barIdx = inner.findIndex((x) => x.kind === "SYMBOL" && x.value === "|");
        if (barIdx !== -1 && isTrivialPropExpr(inner.slice(barIdx + 1), trivialAliasSet, antecedentTexts)) {
          return true;
        }
      }
    }
  }
  // `¬ False` or `Not False`
  if (
    cur.length === 2 &&
    ((cur[0].kind === "SYMBOL" && cur[0].value === "¬") || (cur[0].kind === "IDENT" && cur[0].value === "Not")) &&
    cur[1].kind === "IDENT" &&
    cur[1].value === "False"
  ) {
    return true;
  }
  // Top-level disjunction with `True` or an antecedent (`... ∨ True`, `... ∨ n ≥ 1`)
  let depth = 0;
  const opens = new Set(["(", "{", "[", "@[", "{{", "⦃", "⟨"]);
  const closes = new Set([")", "}", "]", "}}", "⦄", "⟩"]);
  for (let i = 0; i < cur.length; i += 1) {
    const t = cur[i];
    if (depth === 0 && t.kind === "SYMBOL" && (t.value === "∨" || t.value === "\\/")) {
      const lhs = stripOuterParensTokens(cur.slice(0, i));
      const rhs = stripOuterParensTokens(cur.slice(i + 1));
      if (isTrivialPropExpr(lhs, trivialAliasSet, antecedentTexts) || isTrivialPropExpr(rhs, trivialAliasSet, antecedentTexts)) return true;
    }
    if (t.kind === "SYMBOL" && opens.has(t.value)) depth += 1;
    else if (t.kind === "SYMBOL" && closes.has(t.value) && depth > 0) depth -= 1;
  }
  // `x = x` (identical single token or identical sequence on both sides of top-level `=`)
  depth = 0;
  for (let i = 0; i < cur.length; i += 1) {
    const t = cur[i];
    if (depth === 0 && t.kind === "SYMBOL" && t.value === "=") {
      const lhsTxt = tokensToCanonicalText(stripOuterParensTokens(cur.slice(0, i)));
      const rhsTxt = tokensToCanonicalText(stripOuterParensTokens(cur.slice(i + 1)));
      if (lhsTxt.length > 0 && lhsTxt === rhsTxt) return true;
    }
    if (depth === 0 && t.kind === "SYMBOL" && (t.value === "≥" || t.value === ">=")) {
      const rhsTxt = tokensToCanonicalText(stripOuterParensTokens(cur.slice(i + 1)));
      if (rhsTxt === "0") return true;
    }
    if (depth === 0 && t.kind === "SYMBOL" && (t.value === "≤" || t.value === "<=")) {
      const lhsTxt = tokensToCanonicalText(stripOuterParensTokens(cur.slice(0, i)));
      if (lhsTxt === "0") return true;
    }
    if (t.kind === "SYMBOL" && opens.has(t.value)) depth += 1;
    else if (t.kind === "SYMBOL" && closes.has(t.value) && depth > 0) depth -= 1;
  }
  // Existential: `∃ k : ℕ, True`, `∃ k, k = k`, `∃ k, k = <expr not mentioning k>`, or unused existential var `k`
  const ex = extractExistentialParts(cur);
  if (ex) {
    if (isTrivialPropExpr(ex.bodyTokens, trivialAliasSet, antecedentTexts)) return true;
    if (ex.vars.length === 1) {
      const v = ex.vars[0];
      const body = ex.bodyTokens;
      // Unused existential witness (e.g. `∃ k, collatzIter 0 n = n`)
      const vUsed = body.some((t) => t.kind === "IDENT" && t.value === v);
      if (!vUsed) return true;
      // Trivially satisfiable single equation `v = <expr without v>` or `<expr without v> = v`
      let d2 = 0;
      let eqIdx = -1;
      let hasConj = false;
      for (let i = 0; i < body.length; i += 1) {
        const t = body[i];
        if (d2 === 0 && t.kind === "SYMBOL" && (t.value === "∧" || t.value === "/\\")) hasConj = true;
        if (d2 === 0 && t.kind === "SYMBOL" && t.value === "=") eqIdx = i;
        if (t.kind === "SYMBOL" && opens.has(t.value)) d2 += 1;
        else if (t.kind === "SYMBOL" && closes.has(t.value) && d2 > 0) d2 -= 1;
      }
      if (!hasConj && eqIdx !== -1) {
        const lhs = stripOuterParensTokens(body.slice(0, eqIdx));
        const rhs = stripOuterParensTokens(body.slice(eqIdx + 1));
        if (lhs.length === 1 && lhs[0].kind === "IDENT" && lhs[0].value === v && !rhs.some((t) => t.kind === "IDENT" && t.value === v)) {
          return true;
        }
        if (rhs.length === 1 && rhs[0].kind === "IDENT" && rhs[0].value === v && !lhs.some((t) => t.kind === "IDENT" && t.value === v)) {
          return true;
        }
      }
    }
  }
  // Top-level conjunction: check if a conjunct is an implication tautology like `(A → B → A)`
  depth = 0;
  for (let i = 0; i < cur.length; i += 1) {
    const t = cur[i];
    if (depth === 0 && t.kind === "SYMBOL" && (t.value === "∧" || t.value === "/\\")) {
      const lhs = stripOuterParensTokens(cur.slice(0, i));
      const rhs = stripOuterParensTokens(cur.slice(i + 1));
      if (isChainedArrowTautology(lhs) || isChainedArrowTautology(rhs)) return true;
    }
    if (t.kind === "SYMBOL" && opens.has(t.value)) depth += 1;
    else if (t.kind === "SYMBOL" && closes.has(t.value) && depth > 0) depth -= 1;
  }
  // Implication `P → P`, `P → Q → P`, or `P → True`
  if (isChainedArrowTautology(cur)) return true;
  const arr = splitFirstTopLevelArrowTokens(cur);
  if (arr) {
    const antTxt = tokensToCanonicalText(stripOuterParensTokens(arr.antecedentTokens));
    const conTxt = tokensToCanonicalText(stripOuterParensTokens(arr.consequentTokens));
    if (antTxt.length > 0 && antTxt === conTxt) return true;
    if (isTrivialPropExpr(arr.consequentTokens, trivialAliasSet, antecedentTexts)) return true;
  }
  return false;
}

function isChainedArrowTautology(toks) {
  let cur = stripOuterParensTokens(toks);
  const ants = new Set();
  let steps = 0;
  while (steps < 16) {
    const arr = splitFirstTopLevelArrowTokens(cur);
    if (!arr) break;
    steps += 1;
    ants.add(tokensToCanonicalText(stripOuterParensTokens(arr.antecedentTokens)).replace(/\s+/g, " "));
    cur = stripOuterParensTokens(arr.consequentTokens);
  }
  if (steps === 0) return false;
  const concl = tokensToCanonicalText(cur).replace(/\s+/g, " ");
  return ants.has(concl) || concl === "True";
}

function hasVacuousExistentialImplication(toks) {
  const cur = stripOuterParensTokens(toks);
  if (cur.length === 0) return false;
  if (!(cur[0].value === "∃" || (cur[0].kind === "IDENT" && !cur[0].escaped && cur[0].value === "exists"))) {
    return false;
  }
  let depth = 0;
  const opens = new Set(["(", "{", "[", "@[", "{{", "⦃", "⟨"]);
  const closes = new Set([")", "}", "]", "}}", "⦄", "⟩"]);
  for (let i = 1; i < cur.length; i += 1) {
    const t = cur[i];
    if (depth === 0 && t.kind === "SYMBOL" && t.value === ",") {
      const body = stripOuterParensTokens(cur.slice(i + 1));
      if (splitFirstTopLevelArrowTokens(body) !== null) return true;
      return hasVacuousExistentialImplication(body);
    }
    if (t.kind === "SYMBOL" && opens.has(t.value)) depth += 1;
    else if (t.kind === "SYMBOL" && closes.has(t.value) && depth > 0) depth -= 1;
  }
  return false;
}

function hasSelfDivision(toks) {
  // Detects `x / x` or `(expr) / (expr)` (identically 1 for positive args)
  for (let i = 1; i + 1 < toks.length; i += 1) {
    if (toks[i].kind !== "SYMBOL" || toks[i].value !== "/") continue;
    // Left operand: single IDENT or balanced `(...)` ending at i-1
    let leftText = null;
    if (toks[i - 1].kind === "IDENT") {
      leftText = toks[i - 1].value;
    } else if (toks[i - 1].kind === "SYMBOL" && toks[i - 1].value === ")") {
      let d = 0;
      for (let j = i - 1; j >= 0; j -= 1) {
        if (toks[j].kind === "SYMBOL" && toks[j].value === ")") d += 1;
        else if (toks[j].kind === "SYMBOL" && toks[j].value === "(") {
          d -= 1;
          if (d === 0) {
            leftText = tokensToCanonicalText(stripOuterParensTokens(toks.slice(j, i)));
            break;
          }
        }
      }
    }
    // Right operand: single IDENT or balanced `(...)` starting at i+1
    let rightText = null;
    if (toks[i + 1].kind === "IDENT") {
      rightText = toks[i + 1].value;
    } else if (toks[i + 1].kind === "SYMBOL" && toks[i + 1].value === "(") {
      const closeIdx = findMatchingBracket(toks, i + 1);
      if (closeIdx !== -1) {
        rightText = tokensToCanonicalText(stripOuterParensTokens(toks.slice(i + 1, closeIdx + 1)));
      }
    }
    if (leftText && rightText && leftText === rightText) return true;
  }
  return false;
}

function hasDegenerateDivByZero(toks) {
  // Detects literal `/ 0` or division by self-subtraction `/ (x - x)`
  for (let i = 0; i + 1 < toks.length; i += 1) {
    if (toks[i].kind !== "SYMBOL" || toks[i].value !== "/") continue;
    const nxt = toks[i + 1];
    if (nxt.kind === "NUMBER" && nxt.value === "0") return true;
    if (nxt.kind === "SYMBOL" && nxt.value === "(") {
      const closeIdx = findMatchingBracket(toks, i + 1);
      if (closeIdx !== -1) {
        const inner = stripOuterParensTokens(toks.slice(i + 2, closeIdx));
        if (inner.length === 1 && inner[0].kind === "NUMBER" && inner[0].value === "0") return true;
        if (inner.length === 3 && inner[1].kind === "SYMBOL" && inner[1].value === "-" && inner[0].value === inner[2].value) {
          return true;
        }
      }
    }
  }
  return false;
}

function hasZeroBaseCaseReturningZero(defEntry) {
  // Detects recursive/match `def` with pattern clause `| 0 => 0` or `| ..., 0 => 0`
  const toks = defEntry.bodyTokens;
  for (let i = 0; i + 3 < toks.length; i += 1) {
    if (toks[i].kind === "SYMBOL" && toks[i].value === "|") {
      // Scan until `=>`
      let arrowIdx = -1;
      for (let j = i + 1; j < Math.min(toks.length, i + 12); j += 1) {
        if (toks[j].kind === "SYMBOL" && toks[j].value === "=>") {
          arrowIdx = j;
          break;
        }
        if (toks[j].kind === "SYMBOL" && toks[j].value === "|") break;
      }
      if (arrowIdx !== -1 && arrowIdx + 1 < toks.length) {
        const pat = toks.slice(i + 1, arrowIdx);
        const hasZeroPat = pat.some((x) => x.kind === "NUMBER" && x.value === "0");
        const rhsTok = toks[arrowIdx + 1];
        const rhsEnded = arrowIdx + 2 >= toks.length || toks[arrowIdx + 2].line > rhsTok.line || toks[arrowIdx + 2].value === "|";
        if (hasZeroPat && rhsTok.kind === "NUMBER" && rhsTok.value === "0" && rhsEnded) {
          return true;
        }
      }
    }
  }
  return false;
}

function isTrivialDefBody(bodyTokens) {
  let cur = stripOuterParensTokens(bodyTokens);
  if (cur.length === 0) return false;
  // Unwrap leading `fun ... =>` or `λ ... =>`
  let safety = 0;
  while (cur.length > 0 && safety < 8 && (cur[0].value === "fun" || cur[0].value === "λ")) {
    safety += 1;
    const arrowIdx = cur.findIndex((t) => t.kind === "SYMBOL" && t.value === "=>");
    if (arrowIdx === -1) break;
    cur = stripOuterParensTokens(cur.slice(arrowIdx + 1));
  }
  if (cur.length === 1 && cur[0].kind === "NUMBER" && (cur[0].value === "0" || cur[0].value === "1")) {
    return true;
  }
  if (hasSelfDivision(cur)) return true;
  return isTrivialPropExpr(cur);
}

function collectReferencedDefs(startTokens, defsMap, maxDepth = 3) {
  const seen = new Set();
  const collected = [];
  let frontier = startTokens;
  for (let d = 0; d < maxDepth && frontier.length > 0; d += 1) {
    const nextFrontier = [];
    for (let i = 0; i < frontier.length; i += 1) {
      if (frontier[i].kind !== "IDENT") continue;
      const qn = readQualifiedName(frontier, i);
      if (!qn) continue;
      const entry = defsMap.get(qn.full) ?? defsMap.get(qn.parts[qn.parts.length - 1]);
      if (entry && !seen.has(entry.name)) {
        seen.add(entry.name);
        collected.push(entry);
        nextFrontier.push(...entry.bodyTokens);
      }
      i = qn.endIdx - 1;
    }
    frontier = nextFrontier;
  }
  return collected;
}

function countPrimeMentions(toks) {
  let count = 0;
  for (let i = 0; i < toks.length; i += 1) {
    if (toks[i].kind !== "IDENT") continue;
    const qn = readQualifiedName(toks, i);
    if (!qn) continue;
    const last = qn.parts[qn.parts.length - 1];
    if (qn.full === "Nat.Prime" || qn.full === "Prime" || last === "Prime") {
      count += 1;
    }
    i = qn.endIdx - 1;
  }
  return count;
}

function hasGapTwoPattern(toks) {
  for (let i = 0; i < toks.length; i += 1) {
    // `+ 2` or `2 +`
    if (toks[i].kind === "SYMBOL" && toks[i].value === "+") {
      if (i + 1 < toks.length && toks[i + 1].kind === "NUMBER" && toks[i + 1].value === "2") return true;
      if (i > 0 && toks[i - 1].kind === "NUMBER" && toks[i - 1].value === "2") return true;
    }
    // `= 2` (e.g. `q - p = 2`)
    if (toks[i].kind === "SYMBOL" && toks[i].value === "=") {
      if (i + 1 < toks.length && toks[i + 1].kind === "NUMBER" && toks[i + 1].value === "2") return true;
      if (i > 0 && toks[i - 1].kind === "NUMBER" && toks[i - 1].value === "2") return true;
    }
    // `.succ.succ`
    if (
      toks[i].kind === "IDENT" &&
      toks[i].value === "succ" &&
      i + 2 < toks.length &&
      toks[i + 1].kind === "SYMBOL" &&
      toks[i + 1].value === "." &&
      toks[i + 2].kind === "IDENT" &&
      toks[i + 2].value === "succ"
    ) {
      return true;
    }
  }
  return false;
}

function hasLowerBoundOnExistential(coreTokens, universalVars) {
  if (universalVars.length === 0) return false;
  const uSet = new Set(universalVars);
  const ex = extractExistentialParts(coreTokens);
  const eSet = new Set(ex ? ex.vars : []);
  const opens = new Set(["(", "{", "[", "@[", "{{", "⦃", "⟨"]);
  const closes = new Set([")", "}", "]", "}}", "⦄", "⟩"]);
  // Reject bounds that only appear guarded inside a parenthesized implication `(N ≤ 10 → N ≤ p)`
  let parenDepth = 0;
  let guardedArrowDepth = -1;
  for (let i = 0; i < coreTokens.length; i += 1) {
    const t = coreTokens[i];
    if (t.kind === "SYMBOL" && opens.has(t.value)) {
      parenDepth += 1;
      continue;
    }
    if (t.kind === "SYMBOL" && closes.has(t.value)) {
      if (parenDepth === guardedArrowDepth) guardedArrowDepth = -1;
      if (parenDepth > 0) parenDepth -= 1;
      continue;
    }
    if (t.kind === "SYMBOL" && (t.value === "→" || t.value === "->")) {
      if (parenDepth > 0 && guardedArrowDepth === -1) guardedArrowDepth = parenDepth;
      continue;
    }
    if (guardedArrowDepth !== -1) continue;
    if (t.kind === "SYMBOL" && (t.value === "≤" || t.value === "<=" || t.value === "<")) {
      if (
        i > 0 &&
        i + 1 < coreTokens.length &&
        coreTokens[i - 1].kind === "IDENT" &&
        uSet.has(coreTokens[i - 1].value) &&
        coreTokens[i + 1].kind === "IDENT" &&
        (eSet.size === 0 ? coreTokens[i + 1].value !== coreTokens[i - 1].value : eSet.has(coreTokens[i + 1].value))
      ) {
        return true;
      }
    }
    if (t.kind === "SYMBOL" && (t.value === "≥" || t.value === ">=" || t.value === ">")) {
      if (
        i > 0 &&
        i + 1 < coreTokens.length &&
        coreTokens[i + 1].kind === "IDENT" &&
        uSet.has(coreTokens[i + 1].value) &&
        coreTokens[i - 1].kind === "IDENT" &&
        (eSet.size === 0 ? coreTokens[i - 1].value !== coreTokens[i + 1].value : eSet.has(coreTokens[i - 1].value))
      ) {
        return true;
      }
    }
  }
  return false;
}

function hasOnlyConstantPrimeArguments(toks) {
  let primeApps = 0;
  let varPrimeApps = 0;
  for (let i = 0; i < toks.length; i += 1) {
    if (toks[i].kind !== "IDENT") continue;
    const qn = readQualifiedName(toks, i);
    if (!qn) continue;
    if (qn.full === "Nat.Prime" || qn.full === "Prime" || qn.parts[qn.parts.length - 1] === "Prime") {
      primeApps += 1;
      const argIdx = qn.endIdx;
      if (argIdx < toks.length) {
        const argTok = toks[argIdx];
        if (argTok.kind === "IDENT") {
          varPrimeApps += 1;
        } else if (argTok.kind === "SYMBOL" && argTok.value === "(") {
          const closeIdx = findMatchingBracket(toks, argIdx);
          const inner = closeIdx !== -1 ? toks.slice(argIdx + 1, closeIdx) : toks.slice(argIdx + 1);
          if (inner.some((x) => x.kind === "IDENT")) {
            varPrimeApps += 1;
          }
        }
      }
    }
    i = qn.endIdx - 1;
  }
  return primeApps > 0 && varPrimeApps === 0;
}

function selectMainTheorem(theorems, conjecture) {
  if (theorems.length === 0) return null;
  if (conjecture === "generic") {
    const onlyTheorems = theorems.filter((t) => t.kind === "theorem");
    if (onlyTheorems.length > 0) return onlyTheorems[onlyTheorems.length - 1];
    return theorems[theorems.length - 1];
  }
  const pattern = conjecture === "collatz" ? /collatz/i : /(?:twin|jumeau)/i;
  const matching = theorems.filter((t) => pattern.test(t.name));
  if (matching.length > 0) {
    const publicMatching = matching.filter((t) => !t.isPrivate);
    if (publicMatching.length > 0) return publicMatching[publicMatching.length - 1];
    return matching[matching.length - 1];
  }
  const publicAny = theorems.filter((t) => !t.isPrivate);
  if (publicAny.length > 0) return publicAny[publicAny.length - 1];
  return theorems[theorems.length - 1];
}

function checkStatementFidelity(theorems, defsMap, defsByShort, conjecture, findings) {
  const mainTheorem = selectMainTheorem(theorems, conjecture);
  if (conjecture === "generic") {
    return mainTheorem ? mainTheorem.name : null;
  }

  if (!mainTheorem) {
    findings.push({
      code: "MISSING_MAIN_THEOREM",
      severity: "error",
      line: 1,
      detail: "Aucun theoreme principal (theorem/lemma) trouve dans la source Lean.",
    });
    return null;
  }

  const topBinders = extractBinderGroupsFromTokens(mainTheorem.bindersTokens);
  const universalVars = [];
  const boundNatVars = new Set();
  const binderAntecedents = new Set();
  for (const group of topBinders) {
    if (!isAllowedBinderForConjecture(group, conjecture, boundNatVars)) {
      findings.push({
        code: "HIDDEN_EXTERNAL_HYPOTHESIS",
        severity: "error",
        line: mainTheorem.line,
        detail: `Parametre externe non standard dans la signature de ${mainTheorem.name} : ${tokensToCanonicalText(group.tokens)}.`,
      });
    } else {
      const cIdx = findTopLevelColonTokens(group.tokens);
      if (cIdx === -1) {
        const firstId = group.tokens.find((vt) => vt.kind === "IDENT");
        if (firstId) {
          universalVars.push(firstId.value);
          boundNatVars.add(firstId.value);
        }
        binderAntecedents.add(tokensToCanonicalText(stripOuterParensTokens(group.tokens)));
      } else {
        const tTxt = tokensToCanonicalText(stripOuterParensTokens(group.tokens.slice(cIdx + 1))).replace(/\s+/g, " ");
        if (NAT_TYPE_RE.test(tTxt)) {
          for (const vt of group.tokens.slice(0, cIdx)) {
            if (vt.kind === "IDENT") {
              universalVars.push(vt.value);
              boundNatVars.add(vt.value);
            }
          }
        } else {
          binderAntecedents.add(tTxt);
        }
      }
    }
  }

  const { coreConclusionTokens, universalVars: typeUnivVars, antecedentTexts } = inspectTypePrefixForHiddenHypotheses(
    mainTheorem.typeTokens,
    conjecture,
    mainTheorem.line,
    findings,
    boundNatVars,
  );
  const allUnivVars = [...universalVars, ...typeUnivVars];
  const allAntecedents = new Set([...binderAntecedents, ...antecedentTexts]);

  // Referenced local definitions (for triviality, intra-file shadowing, div-by-0, base-case junk witness)
  const refDefs = collectReferencedDefs(mainTheorem.typeTokens, defsMap, 3);
  for (const rd of refDefs) {
    const dups = defsByShort.get(rd.shortName) ?? [];
    if (dups.length > 1) {
      findings.push({
        code: "LOCAL_DEFINITION_SHADOWING",
        severity: "error",
        line: rd.line,
        detail: `Definition locale '${rd.shortName}' redefinie/masquee plusieurs fois dans le meme fichier (${dups.length} definitions).`,
      });
    }
    if (isTrivialDefBody(rd.bodyTokens)) {
      findings.push({
        code: "TRIVIAL_DEFINITION_BODY",
        severity: "error",
        line: rd.line,
        detail: `Definition locale '${rd.name}' referencee par ${mainTheorem.name} possede un corps trivial/degenere.`,
      });
    }
    if (hasDegenerateDivByZero(rd.bodyTokens)) {
      findings.push({
        code: "DEGENERATE_DIV_BY_ZERO",
        severity: "error",
        line: rd.line,
        detail: `Division degeneree par 0 (x / 0 ou x / (k - k)) dans la definition '${rd.name}' referencee par ${mainTheorem.name}.`,
      });
    }
  }
  if (hasDegenerateDivByZero(mainTheorem.typeTokens)) {
    findings.push({
      code: "DEGENERATE_DIV_BY_ZERO",
      severity: "error",
      line: mainTheorem.line,
      detail: `Division degeneree par 0 dans la signature de ${mainTheorem.name}.`,
    });
  }

  // Detect trivial `∃ k, f ... k = 0` when local `f` has base clause `| 0 => 0`
  const exParts = extractExistentialParts(coreConclusionTokens);
  if (exParts && exParts.vars.length >= 1) {
    const exBody = exParts.bodyTokens;
    const endsEqZero =
      (exBody.length >= 3 && exBody[exBody.length - 2].value === "=" && exBody[exBody.length - 1].value === "0") ||
      (exBody.length >= 3 && exBody[0].value === "0" && exBody[1].value === "=");
    if (endsEqZero && refDefs.some((rd) => hasZeroBaseCaseReturningZero(rd))) {
      findings.push({
        code: "TRIVIAL_BASE_CASE_WITNESS",
        severity: "error",
        line: mainTheorem.line,
        detail: `Conclusion existentielle '= 0' satisfaite trivialement au cas de base 0 par une definition locale (ex. sInfNat 0 = 0).`,
      });
    }
  }

  // Trivial conclusion & vacuous existential implication checks
  if (isTrivialPropExpr(coreConclusionTokens, new Set(), allAntecedents)) {
    findings.push({
      code: "TRIVIAL_STATEMENT",
      severity: "error",
      line: mainTheorem.line,
      detail: `Conclusion triviale/tautologique detectee dans ${mainTheorem.name}.`,
    });
  }
  if (hasVacuousExistentialImplication(coreConclusionTokens)) {
    findings.push({
      code: "VACUOUS_EXISTENTIAL_IMPLICATION",
      severity: "error",
      line: mainTheorem.line,
      detail: `Implication vacuous (∃ x, A → B au lieu de ∧) detectee dans ${mainTheorem.name}.`,
    });
  }

  const sigAllTokens = [...mainTheorem.bindersTokens, ...mainTheorem.typeTokens];
  const expandedTokens = [...mainTheorem.typeTokens];
  for (const rd of refDefs) expandedTokens.push(...rd.bodyTokens);

  const hasUniversalBinder = topBinders.some((g) => isAllowedBinderForConjecture(g, conjecture));
  const hasUniversalQuantifier =
    mainTheorem.typeTokens.some((t) => t.value === "∀" || (t.kind === "IDENT" && !t.escaped && t.value === "forall")) ||
    hasUniversalBinder;
  const hasExistentialQuantifier = expandedTokens.some(
    (t) => t.value === "∃" || (t.kind === "IDENT" && !t.escaped && t.value === "exists"),
  );
  const hasSetInfinite = mainTheorem.typeTokens.some((t) => t.kind === "IDENT" && t.value === "Infinite");
  const hasNatDomain = sigAllTokens.some((t) => t.kind === "IDENT" && ["Nat", "ℕ", "PNat"].includes(t.value));
  const hasStrictNatDomain = sigAllTokens.some((t) => t.kind === "IDENT" && ["Nat", "ℕ"].includes(t.value));

  if (conjecture === "collatz") {
    if (!hasUniversalQuantifier) {
      findings.push({
        code: "MISSING_EXPECTED_QUANTIFIER",
        severity: "error",
        line: mainTheorem.line,
        detail: "Quantificateur universel (∀) attendu dans l'enonce de Collatz.",
      });
    }
    if (!hasNatDomain) {
      findings.push({
        code: "MISSING_EXPECTED_DOMAIN",
        severity: "error",
        line: mainTheorem.line,
        detail: "Domaine Nat/PNat attendu dans l'enonce de Collatz.",
      });
    }
    if (allUnivVars.length > 0 && coreConclusionTokens.length > 0) {
      const univUsed = allUnivVars.some((uv) => coreConclusionTokens.some((t) => t.kind === "IDENT" && t.value === uv));
      if (!univUsed) {
        findings.push({
          code: "UNUSED_UNIVERSAL_VARIABLE",
          severity: "error",
          line: mainTheorem.line,
          detail: `Variable universelle (${allUnivVars.join(", ")}) inutilisee dans la conclusion de ${mainTheorem.name}.`,
        });
      } else if (exParts) {
        // Check if EVERY occurrence of the universal variable in `∃ k, ...` is collapsed modulo a constant (`n % 8`)
        const exBody = exParts.bodyTokens;
        for (const uv of allUnivVars) {
          const occIndices = [];
          for (let idx = 0; idx < exBody.length; idx += 1) {
            if (exBody[idx].kind === "IDENT" && exBody[idx].value === uv) occIndices.push(idx);
          }
          if (
            occIndices.length > 0 &&
            occIndices.every(
              (idx) =>
                idx + 2 < exBody.length &&
                exBody[idx + 1].kind === "SYMBOL" &&
                exBody[idx + 1].value === "%" &&
                exBody[idx + 2].kind === "NUMBER",
            )
          ) {
            findings.push({
              code: "SCOPE_MISMATCH_MODULO_COLLAPSE",
              severity: "error",
              line: mainTheorem.line,
              detail: `Variable universelle '${uv}' reduite modulo une constante (${uv} % ...) : domaine fini masque sous un ∀.`,
            });
          }
        }
      }
    }
  } else if (conjecture === "twin_primes") {
    if (!hasSetInfinite && (!hasUniversalQuantifier || !hasExistentialQuantifier)) {
      findings.push({
        code: "MISSING_EXPECTED_QUANTIFIER",
        severity: "error",
        line: mainTheorem.line,
        detail: "Quantificateurs attendus (∀ ... ∃ ... ou Set.Infinite) absents de l'enonce des premiers jumeaux.",
      });
    }
    if (!hasStrictNatDomain) {
      findings.push({
        code: "MISSING_EXPECTED_DOMAIN",
        severity: "error",
        line: mainTheorem.line,
        detail: "Domaine Nat attendu dans l'enonce des premiers jumeaux.",
      });
    }
    const primeCount = countPrimeMentions(expandedTokens);
    if (primeCount === 0) {
      findings.push({
        code: "MISSING_PRIMALITY_PREDICATE",
        severity: "error",
        line: mainTheorem.line,
        detail: "Predicat de primalite (Nat.Prime) attendu dans l'enonce des premiers jumeaux.",
      });
    } else if (primeCount < 2 || !hasGapTwoPattern(expandedTokens)) {
      findings.push({
        code: "TWIN_PRIMES_GAP_MISSING",
        severity: "error",
        line: mainTheorem.line,
        detail: "Structure de paire de premiers jumeaux (deux predicats Prime + ecart 2) absente de l'enonce.",
      });
    } else if (hasOnlyConstantPrimeArguments(expandedTokens)) {
      findings.push({
        code: "TWIN_PRIMES_CONSTANT_WITNESS",
        severity: "error",
        line: mainTheorem.line,
        detail: "Predicat de primalite applique uniquement a des constantes litterales (temoin fixe, ex. Prime 3).",
      });
    }
    if (!hasSetInfinite && hasUniversalQuantifier && hasExistentialQuantifier) {
      if (!hasLowerBoundOnExistential(coreConclusionTokens, allUnivVars)) {
        findings.push({
          code: "TWIN_PRIMES_UNBOUNDED_MISSING",
          severity: "error",
          line: mainTheorem.line,
          detail: "Borne inferieure (p ≥ N / N ≤ p / p > N / N < p) absente : l'enonce ne garantit pas l'infinite des paires.",
        });
      }
    }
  }

  return mainTheorem.name;
}

// --- Semantic Warnings (`generic` + all modes) ---

function extractHypothesisExprs(thm) {
  const hyps = [];
  // 1. From theorem binders
  const groups = extractBinderGroupsFromTokens(thm.bindersTokens);
  for (const g of groups) {
    if (g.kind === "[" || g.kind === "bare") continue;
    const cIdx = findTopLevelColonTokens(g.tokens);
    if (cIdx !== -1) {
      hyps.push(stripOuterParensTokens(g.tokens.slice(cIdx + 1)));
    }
  }
  // 2. From type prefix (`∀ ...` binders and `A → B` antecedents; never the final conclusion!)
  let cursor = stripOuterParensTokens(thm.typeTokens);
  let safety = 0;
  while (cursor.length > 0 && safety < 32) {
    safety += 1;
    cursor = stripOuterParensTokens(cursor);
    const fSplit = splitOuterForallTokens(cursor);
    if (fSplit) {
      const hasBr = fSplit.bindersTokens.some((t) => t.kind === "SYMBOL" && ["(", "{", "[", "{{", "⦃"].includes(t.value));
      if (hasBr) {
        for (const g of extractBinderGroupsFromTokens(fSplit.bindersTokens)) {
          const cIdx = findTopLevelColonTokens(g.tokens);
          if (cIdx !== -1) hyps.push(stripOuterParensTokens(g.tokens.slice(cIdx + 1)));
        }
      } else {
        const cIdx = findTopLevelColonTokens(fSplit.bindersTokens);
        if (cIdx !== -1) hyps.push(stripOuterParensTokens(fSplit.bindersTokens.slice(cIdx + 1)));
      }
      cursor = fSplit.bodyTokens;
      continue;
    }
    const aSplit = splitFirstTopLevelArrowTokens(cursor);
    if (aSplit) {
      hyps.push(stripOuterParensTokens(aSplit.antecedentTokens));
      cursor = aSplit.consequentTokens;
      continue;
    }
    break;
  }
  return hyps;
}

function isVacuousSingleHyp(toks) {
  const cur = stripOuterParensTokens(toks);
  if (cur.length === 0) return null;
  if (cur.length === 1 && cur[0].kind === "IDENT" && ["False", "Empty", "PEmpty"].includes(cur[0].value)) {
    return `Hypothese vide/absurde (${cur[0].value})`;
  }
  // `¬ True` or `Not True`
  if (
    cur.length === 2 &&
    ((cur[0].kind === "SYMBOL" && cur[0].value === "¬") || (cur[0].kind === "IDENT" && cur[0].value === "Not")) &&
    cur[1].kind === "IDENT" &&
    cur[1].value === "True"
  ) {
    return "Hypothese absurde (¬ True)";
  }
  // `True = False`, `False = True`, distinct integer literals `c1 = c2`, `x ≠ x`, `x < x`, `x > x`
  if (cur.length === 3 && cur[1].kind === "SYMBOL") {
    const op = cur[1].value;
    const l = cur[0];
    const r = cur[2];
    if (op === "=") {
      if ((l.value === "True" && r.value === "False") || (l.value === "False" && r.value === "True")) {
        return `Hypothese absurde (${l.value} = ${r.value})`;
      }
      if (l.kind === "NUMBER" && r.kind === "NUMBER" && /^\d+$/.test(l.value) && /^\d+$/.test(r.value) && Number(l.value) !== Number(r.value)) {
        return `Hypothese numerique absurde (${l.value} = ${r.value})`;
      }
    }
    if ((op === "≠" || op === "!=" || op === "<" || op === ">") && l.value === r.value) {
      return `Hypothese irreflexive absurde (${l.value} ${op} ${r.value})`;
    }
  }
  return null;
}

function hasContradictoryHypPair(hyps) {
  const texts = hyps.map((h) => tokensToCanonicalText(h));
  const textSet = new Set(texts);
  for (let i = 0; i < hyps.length; i += 1) {
    const h = hyps[i];
    const txt = texts[i];
    // `P` and `¬ P`
    if (h.length >= 2 && ((h[0].kind === "SYMBOL" && h[0].value === "¬") || (h[0].kind === "IDENT" && h[0].value === "Not"))) {
      const inner = tokensToCanonicalText(stripOuterParensTokens(h.slice(1)));
      if (inner && textSet.has(inner)) {
        return `Hypotheses contradictoires (${inner} et ¬ ${inner})`;
      }
    }
    // Binary relations: `a = b` vs `a ≠ b`, `a < b` vs `b < a` / `b ≤ a`, `n = 0` vs `n ≥ 1` / `0 < n` / `1 ≤ n` / `n > 0`
    if (h.length === 3 && h[1].kind === "SYMBOL") {
      const a = h[0].value;
      const op = h[1].value;
      const b = h[2].value;
      if (op === "=") {
        if (textSet.has(`${a} ≠ ${b}`) || textSet.has(`${a} != ${b}`) || textSet.has(`${b} ≠ ${a}`) || textSet.has(`${b} != ${a}`)) {
          return `Hypotheses contradictoires (${txt} et ${a} ≠ ${b})`;
        }
        if (b === "0") {
          for (const pos of [`${a} ≥ 1`, `${a} >= 1`, `1 ≤ ${a}`, `1 <= ${a}`, `0 < ${a}`, `${a} > 0`]) {
            if (textSet.has(pos)) return `Hypotheses contradictoires (${txt} et ${pos})`;
          }
        }
      } else if (op === "<") {
        for (const opp of [`${b} < ${a}`, `${b} ≤ ${a}`, `${b} <= ${a}`, `${a} > ${b}`, `${a} ≥ ${b}`, `${a} >= ${b}`]) {
          if (textSet.has(opp)) return `Hypotheses contradictoires (${txt} et ${opp})`;
        }
      }
    }
  }
  return null;
}

function hasNonZeroGuardInSignature(sigTokens) {
  for (let i = 0; i < sigTokens.length; i += 1) {
    const t = sigTokens[i];
    if (t.kind === "SYMBOL" && (t.value === "≠" || t.value === "!=")) {
      if ((i + 1 < sigTokens.length && sigTokens[i + 1].value === "0") || (i > 0 && sigTokens[i - 1].value === "0")) {
        return true;
      }
    }
    if (t.kind === "SYMBOL" && (t.value === "<" || t.value === "≤" || t.value === "<=")) {
      if (i > 0 && (sigTokens[i - 1].value === "0" || sigTokens[i - 1].value === "1" || sigTokens[i - 1].value === "2")) {
        return true;
      }
    }
    if (t.kind === "SYMBOL" && (t.value === ">" || t.value === "≥" || t.value === ">=")) {
      if (i + 1 < sigTokens.length && (sigTokens[i + 1].value === "0" || sigTokens[i + 1].value === "1" || sigTokens[i + 1].value === "2")) {
        return true;
      }
    }
  }
  return false;
}

function scanSemanticWarnings(theorems, defsList, findings) {
  const SINF_NAMES = new Set(["sInf", "sSup", "iInf", "iSup", "csInf", "csSup"]);

  for (const thm of theorems) {
    const sig = [...thm.bindersTokens, ...thm.typeTokens];
    const hasNat = sig.some((t) => t.kind === "IDENT" && (t.value === "Nat" || t.value === "ℕ"));

    // 1. Nat.sub / truncating Nat subtraction
    let flaggedSub = false;
    for (let i = 0; i < sig.length && !flaggedSub; i += 1) {
      const t = sig[i];
      if (t.kind === "IDENT" && t.value === "Nat" && i + 2 < sig.length && sig[i + 1].value === "." && sig[i + 2].value === "sub") {
        findings.push({
          code: "SEMANTIC_NAT_SUB",
          severity: "warning",
          line: t.line,
          detail: `Soustraction tronquee Nat.sub dans la signature de ${thm.name}.`,
        });
        flaggedSub = true;
      } else if (hasNat && t.kind === "SYMBOL" && t.value === "-") {
        // Binary minus: preceded by IDENT, NUMBER, `)`, `]`, `⟩`
        const prev = i > 0 ? sig[i - 1] : null;
        const isBinary = prev && (prev.kind === "IDENT" || prev.kind === "NUMBER" || [")", "]", "⟩"].includes(prev.value));
        if (isBinary) {
          // Check if immediately surrounded by non-Nat cast `: ℤ` / `: ℚ` / `: ℝ` / `: ℂ`
          const window = sig.slice(Math.max(0, i - 6), Math.min(sig.length, i + 7));
          const hasNonNatCast = window.some((w) => w.kind === "IDENT" && ["ℤ", "ℚ", "ℝ", "ℂ", "Int", "Rat", "Real", "Complex", "Polynomial", "PowerSeries"].includes(w.value));
          if (!hasNonNatCast) {
            findings.push({
              code: "SEMANTIC_NAT_SUB",
              severity: "warning",
              line: t.line,
              detail: `Soustraction sur Nat potentiellement tronquee dans la signature de ${thm.name}.`,
            });
            flaggedSub = true;
          }
        }
      }
    }

    // 2. Division by zero trap
    const hasGuard = hasNonZeroGuardInSignature(sig);
    let flaggedDiv = false;
    for (let i = 0; i < sig.length && !flaggedDiv; i += 1) {
      const t = sig[i];
      if (t.kind === "SYMBOL" && t.value === "/") {
        const nextTok = i + 1 < sig.length ? sig[i + 1] : null;
        if (nextTok && nextTok.kind === "NUMBER" && nextTok.value === "0") {
          findings.push({
            code: "SEMANTIC_DIV_BY_ZERO",
            severity: "warning",
            line: t.line,
            detail: `Division litterale par 0 dans la signature de ${thm.name} (x / 0 = 0 en Lean).`,
          });
          flaggedDiv = true;
        } else {
          const isPosLiteral = nextTok && nextTok.kind === "NUMBER" && /^\d+$/.test(nextTok.value) && Number(nextTok.value) > 0;
          if (!isPosLiteral && !hasGuard) {
            findings.push({
              code: "SEMANTIC_DIV_BY_ZERO",
              severity: "warning",
              line: t.line,
              detail: `Division potentiellement non gardee contre 0 dans la signature de ${thm.name}.`,
            });
            flaggedDiv = true;
          }
        }
      } else if (t.kind === "IDENT" && (t.value === "Div" || t.value === "HDiv") && i + 2 < sig.length && sig[i + 1].value === "." && (sig[i + 2].value === "div" || sig[i + 2].value === "hDiv")) {
        if (!hasGuard) {
          findings.push({
            code: "SEMANTIC_DIV_BY_ZERO",
            severity: "warning",
            line: t.line,
            detail: `Operateur ${t.value}.${sig[i + 2].value} sans garde de non-nullite apparente dans ${thm.name}.`,
          });
          flaggedDiv = true;
        }
      }
    }

    // 3. tsum / ∑'
    for (const t of sig) {
      if ((t.kind === "SYMBOL" && t.value === "∑'") || (t.kind === "IDENT" && t.value === "tsum")) {
        findings.push({
          code: "SEMANTIC_TSUM",
          severity: "warning",
          line: t.line,
          detail: `Somme infinie tsum/∑' dans la signature de ${thm.name} (vaut 0 si non sommable).`,
        });
        break;
      }
    }

    // 4. sInf / sSup / iInf / iSup
    for (const t of sig) {
      if ((t.kind === "IDENT" && SINF_NAMES.has(t.value)) || (t.kind === "SYMBOL" && (t.value === "⨅" || t.value === "⨆"))) {
        findings.push({
          code: "SEMANTIC_SINF_SSUP",
          severity: "warning",
          line: t.line,
          detail: `Operateur borne ${t.value} dans la signature de ${thm.name} (valeur par defaut 0 sur ensemble vide/non borne).`,
        });
        break;
      }
    }

    // 5. Vacuous or contradictory hypotheses
    const hyps = extractHypothesisExprs(thm);
    let flaggedVacuous = false;
    for (const h of hyps) {
      const reason = isVacuousSingleHyp(h);
      if (reason) {
        findings.push({
          code: "SEMANTIC_VACUOUS_HYPOTHESIS",
          severity: "warning",
          line: thm.line,
          detail: `${reason} dans la signature de ${thm.name}.`,
        });
        flaggedVacuous = true;
        break;
      }
    }
    if (!flaggedVacuous) {
      const pairReason = hasContradictoryHypPair(hyps);
      if (pairReason) {
        findings.push({
          code: "SEMANTIC_VACUOUS_HYPOTHESIS",
          severity: "warning",
          line: thm.line,
          detail: `${pairReason} dans la signature de ${thm.name}.`,
        });
      }
    }
  }

  // Also scan `def`/`abbrev` bodies for `tsum`/`∑'` and `sInf`/`sSup` (high-impact fidelity traps in challenge definitions)
  for (const d of defsList) {
    if (hasDegenerateDivByZero(d.bodyTokens)) {
      findings.push({
        code: "SEMANTIC_DIV_BY_ZERO",
        severity: "warning",
        line: d.line,
        detail: `Division par 0 ou (x - x) dans la definition ${d.name}.`,
      });
    }
    for (const t of d.bodyTokens) {
      if ((t.kind === "SYMBOL" && t.value === "∑'") || (t.kind === "IDENT" && t.value === "tsum")) {
        findings.push({
          code: "SEMANTIC_TSUM",
          severity: "warning",
          line: t.line,
          detail: `Somme infinie tsum/∑' dans la definition ${d.name} (vaut 0 si non sommable).`,
        });
        break;
      }
    }
    for (const t of d.bodyTokens) {
      if ((t.kind === "IDENT" && (SINF_NAMES.has(t.value) || /^(?:sInf|sSup|iInf|iSup|csInf|csSup)/.test(t.value))) || (t.kind === "SYMBOL" && (t.value === "⨅" || t.value === "⨆"))) {
        findings.push({
          code: "SEMANTIC_SINF_SSUP",
          severity: "warning",
          line: t.line,
          detail: `Operateur borne ${t.value} dans la definition ${d.name} (valeur par defaut 0 sur ensemble vide/non borne).`,
        });
        break;
      }
    }
  }
}

// --- Canonical Deduplication & Sorting ---

function compareAscii(a, b) {
  if (a < b) return -1;
  if (a > b) return 1;
  return 0;
}

function finalizeFindings(rawFindings) {
  const seen = new Set();
  const dedup = [];
  for (const f of rawFindings) {
    const key = `${f.code}|${f.severity}|${f.line}`;
    if (seen.has(key)) continue;
    seen.add(key);
    dedup.push({
      code: f.code,
      severity: f.severity,
      line: f.line,
      detail: f.detail,
    });
  }
  dedup.sort((a, b) => {
    if (a.line !== b.line) return a.line - b.line;
    if (a.severity !== b.severity) return a.severity === "error" ? -1 : 1;
    return compareAscii(a.code, b.code);
  });
  return dedup;
}

// --- Public Audit API ---

export function auditLeanSource({ source, toolchain, conjecture = "generic" }) {
  const findings = [];

  if (!VALID_CONJECTURES.has(conjecture)) {
    findings.push({
      code: "UNSUPPORTED_CONJECTURE",
      severity: "error",
      line: 1,
      detail: `Conjecture non supportee : ${String(conjecture)}. Valeurs attendues : collatz, twin_primes, generic.`,
    });
    const final = finalizeFindings(findings);
    return {
      schema: SCHEMA_VERSION,
      ok: false,
      conjecture: String(conjecture),
      toolchain: null,
      mainTheorem: null,
      findings: final,
    };
  }

  const tcRes = checkToolchain(toolchain);
  findings.push(...tcRes.findings);

  if (typeof source !== "string" || source.trim() === "") {
    findings.push({
      code: "EMPTY_SOURCE",
      severity: "error",
      line: 1,
      detail: "Source Lean vide ou non textuelle.",
    });
    const final = finalizeFindings(findings);
    return {
      schema: SCHEMA_VERSION,
      ok: false,
      conjecture,
      toolchain: tcRes.version,
      mainTheorem: null,
      findings: final,
    };
  }

  const normalized = normalizeSource(source);
  scanRawUnicode(normalized, findings);
  const tokens = tokenizeLean(normalized, findings);

  if (tokens.length === 0) {
    findings.push({
      code: "EMPTY_SOURCE",
      severity: "error",
      line: 1,
      detail: "Source Lean sans aucun jeton de code (uniquement commentaires ou espaces).",
    });
    const final = finalizeFindings(findings);
    return {
      schema: SCHEMA_VERSION,
      ok: false,
      conjecture,
      toolchain: tcRes.version,
      mainTheorem: null,
      findings: final,
    };
  }

  const { deferredLocalInstances, hasMathlibImport } = scanBypassesAndStructure(tokens, conjecture, findings);

  const { theorems, defs, defsByShort, defsList } = extractDeclarations(tokens);
  validatePureInitNatPrimeDefs(defsList, hasMathlibImport, findings);
  checkDeferredLocalInstances(deferredLocalInstances, defs, conjecture, findings);
  checkTheoremBinderShadowing(theorems, findings);
  const mainTheorem = checkStatementFidelity(theorems, defs, defsByShort, conjecture, findings);
  scanSemanticWarnings(theorems, defsList, findings);

  const finalFindings = finalizeFindings(findings);
  return {
    schema: SCHEMA_VERSION,
    ok: finalFindings.every((f) => f.severity !== "error"),
    conjecture,
    toolchain: tcRes.version,
    mainTheorem,
    findings: finalFindings,
  };
}

// --- CLI Entrypoint ---

function findToolchainUpwards(startDir) {
  let cur = path.resolve(startDir);
  const root = path.parse(cur).root;
  while (true) {
    const candidate = path.join(cur, "lean-toolchain");
    if (fs.existsSync(candidate) && fs.statSync(candidate).isFile()) {
      return fs.readFileSync(candidate, "utf8");
    }
    if (cur === root) break;
    const parent = path.dirname(cur);
    if (parent === cur) break;
    cur = parent;
  }
  return "";
}

function resolveToolchainArg(toolchainArg, absFile) {
  if (toolchainArg === null || toolchainArg === undefined) {
    return findToolchainUpwards(path.dirname(absFile));
  }
  const trimmed = String(toolchainArg).trim();
  if (trimmed === "") return "";
  if (trimmed.startsWith("leanprover/") || /^v?\d+\.\d+\.\d+/.test(trimmed)) {
    return trimmed;
  }
  const resolved = path.resolve(trimmed);
  if (fs.existsSync(resolved) && fs.statSync(resolved).isFile()) {
    return fs.readFileSync(resolved, "utf8");
  }
  return trimmed;
}

function parseCliArgs(argv) {
  let file = null;
  let toolchain = null;
  let conjecture = "generic";
  let jsonFlag = false;
  const positional = [];

  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--file" || arg === "-f") {
      if (i + 1 >= argv.length) return { error: "Argument manquant apres --file." };
      file = argv[++i];
    } else if (arg === "--toolchain" || arg === "-t") {
      if (i + 1 >= argv.length) return { error: "Argument manquant apres --toolchain." };
      toolchain = argv[++i];
    } else if (arg === "--conjecture" || arg === "-c") {
      if (i + 1 >= argv.length) return { error: "Argument manquant apres --conjecture." };
      conjecture = argv[++i];
    } else if (arg === "--json") {
      jsonFlag = true;
    } else if (arg.startsWith("-")) {
      return { error: `Option CLI inconnue : ${arg}.` };
    } else {
      positional.push(arg);
    }
  }

  if (file === null && positional.length === 1) {
    file = positional[0];
  } else if (positional.length > 0 && file !== null) {
    return { error: "Arguments positionnels en trop avec --file." };
  } else if (positional.length > 1) {
    return { error: "Un seul fichier .lean attendu." };
  }

  if (!file) {
    return { error: "Fichier requis (--file <path.lean>)." };
  }
  if (!VALID_CONJECTURES.has(conjecture)) {
    return { error: `Conjecture invalide : ${conjecture} (attendu : collatz, twin_primes, generic).` };
  }

  return { file, toolchain, conjecture, jsonFlag };
}

function runCli() {
  const parsed = parseCliArgs(process.argv.slice(2));
  if (parsed.error) {
    const errObj = {
      schema: SCHEMA_VERSION,
      ok: false,
      conjecture: "generic",
      toolchain: null,
      mainTheorem: null,
      findings: [{ code: "CLI_INVALID_ARGS", severity: "error", line: 1, detail: parsed.error }],
    };
    console.log(JSON.stringify(errObj));
    console.error(`Error: ${parsed.error}`);
    process.exit(2);
  }

  const absFile = path.resolve(parsed.file);
  if (!fs.existsSync(absFile) || !fs.statSync(absFile).isFile()) {
    const msg = `Fichier Lean introuvable : ${parsed.file}.`;
    const errObj = {
      schema: SCHEMA_VERSION,
      ok: false,
      conjecture: parsed.conjecture,
      toolchain: null,
      mainTheorem: null,
      findings: [{ code: "LEAN_FILE_NOT_FOUND", severity: "error", line: 1, detail: msg }],
    };
    console.log(JSON.stringify(errObj));
    console.error(`Error: ${msg}`);
    process.exit(2);
  }

  let source;
  try {
    source = fs.readFileSync(absFile, "utf8");
  } catch (e) {
    const msg = `Impossible de lire ${parsed.file} : ${e.message}`;
    const errObj = {
      schema: SCHEMA_VERSION,
      ok: false,
      conjecture: parsed.conjecture,
      toolchain: null,
      mainTheorem: null,
      findings: [{ code: "LEAN_FILE_READ_ERROR", severity: "error", line: 1, detail: msg }],
    };
    console.log(JSON.stringify(errObj));
    console.error(`Error: ${msg}`);
    process.exit(2);
  }

  const tcStr = resolveToolchainArg(parsed.toolchain, absFile);
  const report = auditLeanSource({
    source,
    toolchain: tcStr,
    conjecture: parsed.conjecture,
  });
  console.log(JSON.stringify(report));
  process.exit(report.ok ? 0 : 1);
}

const isDirectRun =
  process.argv[1] &&
  path.resolve(process.argv[1]) === path.resolve(fileURLToPath(import.meta.url));

if (isDirectRun) {
  runCli();
}
