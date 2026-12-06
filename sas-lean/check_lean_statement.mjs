import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const DEFAULT_PINNED_STATEMENTS_PATH = path.resolve(HERE, "../catalog/pinned-statements.json");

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

const KERNEL_BYPASS_RULES = [
  {
    code: "KERNEL_BYPASS_SORRY",
    regex: /(?<![A-Za-z0-9_'])sorry(?![A-Za-z0-9_'])/g,
    detail: "Mot-cle sorry detecte (preuve incomplete).",
  },
  {
    code: "KERNEL_BYPASS_ADMIT",
    regex: /(?<![A-Za-z0-9_'])admit(?![A-Za-z0-9_'])/g,
    detail: "Tactique admit detectee (preuve incomplete).",
  },
  {
    code: "KERNEL_BYPASS_AXIOM",
    regex: /(?<![A-Za-z0-9_'])axiom(?![A-Za-z0-9_'])/g,
    detail: "Declaration axiom detectee (axiome externe non prouve).",
  },
  {
    code: "KERNEL_BYPASS_OPAQUE",
    regex: /(?<![A-Za-z0-9_'])opaque(?![A-Za-z0-9_'])/g,
    detail: "Declaration opaque detectee (definition opaque non justifiee).",
  },
  {
    code: "KERNEL_BYPASS_IMPLEMENTED_BY",
    regex: /@\[[^\]]*\bimplemented_by\b[^\]]*\]/g,
    detail: "Attribut @[implemented_by ...] detecte (substitution d'implementation).",
  },
  {
    code: "KERNEL_BYPASS_EXTERN",
    regex: /@\[[^\]]*\bextern\b[^\]]*\]/g,
    detail: "Attribut @[extern ...] detecte (liaison externe).",
  },
  {
    code: "KERNEL_BYPASS_UNSAFE",
    regex: /(?<![A-Za-z0-9_'])unsafe(?![A-Za-z0-9_'])/g,
    detail: "Modificateur unsafe detecte (contournement des garanties du noyau).",
  },
  {
    code: "KERNEL_BYPASS_EVAL",
    regex: /(?<![A-Za-z0-9_'])#eval(?![A-Za-z0-9_'])/g,
    detail: "Commande #eval detectee (execution hors noyau a la compilation).",
  },
  {
    code: "KERNEL_BYPASS_INITIALIZE",
    regex: /(?<![A-Za-z0-9_'])initialize(?![A-Za-z0-9_'])/g,
    detail: "Declaration initialize detectee (execution a l'initialisation).",
  },
  {
    code: "KERNEL_BYPASS_MACRO",
    regex: /(?<![A-Za-z0-9_'])(?:macro|macro_rules)(?![A-Za-z0-9_'])/g,
    detail: "Declaration macro/macro_rules custom detectee (risque de reecriture a la compilation).",
  },
  {
    code: "KERNEL_BYPASS_ELAB",
    regex: /(?<![A-Za-z0-9_'])(?:elab|elab_rules)(?![A-Za-z0-9_'])/g,
    detail: "Declaration elab/elab_rules custom detectee (risque d'execution a l'elaboration).",
  },
  {
    code: "KERNEL_BYPASS_SYNTAX",
    regex: /(?<![A-Za-z0-9_'])(?:syntax|declare_syntax_cat)(?![A-Za-z0-9_'])/g,
    detail: "Declaration syntax custom detectee (extension syntaxique non standard).",
  },
];

const SIMPLE_NAT_BOUND_RE =
  /^(?:[A-Za-z_][A-Za-z0-9_']*\s*(?:≥|>=|>)\s*[01]|[01]\s*(?:≤|<=|<)\s*[A-Za-z_][A-Za-z0-9_']*|[A-Za-z_][A-Za-z0-9_']*\s*(?:≠|!=)\s*0)$/;

const NAT_TYPE_RE = /^(?:Nat|ℕ|PNat|ℕ\+)$/;
const STRICT_NAT_TYPE_RE = /^(?:Nat|ℕ)$/;

function offsetToLine(text, offset) {
  let line = 1;
  for (let i = 0; i < offset && i < text.length; i += 1) {
    if (text[i] === "\n") line += 1;
  }
  return line;
}

function stripCommentsAndStrings(source) {
  const out = new Array(source.length);
  let i = 0;
  let blockDepth = 0;
  let inLineComment = false;
  let inString = false;

  while (i < source.length) {
    const ch = source[i];
    const next = i + 1 < source.length ? source[i + 1] : "";

    if (inLineComment) {
      if (ch === "\n") {
        inLineComment = false;
        out[i] = "\n";
      } else {
        out[i] = " ";
      }
      i += 1;
      continue;
    }

    if (blockDepth > 0) {
      if (ch === "/" && next === "-") {
        blockDepth += 1;
        out[i] = " ";
        out[i + 1] = " ";
        i += 2;
        continue;
      }
      if (ch === "-" && next === "/") {
        blockDepth -= 1;
        out[i] = " ";
        out[i + 1] = " ";
        i += 2;
        continue;
      }
      out[i] = ch === "\n" ? "\n" : " ";
      i += 1;
      continue;
    }

    if (inString) {
      if (ch === "\\" && i + 1 < source.length) {
        out[i] = " ";
        out[i + 1] = next === "\n" ? "\n" : " ";
        i += 2;
        continue;
      }
      if (ch === '"') {
        inString = false;
        out[i] = " ";
        i += 1;
        continue;
      }
      out[i] = ch === "\n" ? "\n" : " ";
      i += 1;
      continue;
    }

    if (ch === "-" && next === "-") {
      inLineComment = true;
      out[i] = " ";
      out[i + 1] = " ";
      i += 2;
      continue;
    }

    if (ch === "/" && next === "-") {
      blockDepth = 1;
      out[i] = " ";
      out[i + 1] = " ";
      i += 2;
      continue;
    }

    if (ch === '"') {
      inString = true;
      out[i] = " ";
      i += 1;
      continue;
    }

    out[i] = ch;
    i += 1;
  }

  return out.join("");
}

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
    return { ok: false, version: null, major: null, minor: null, patch: null, findings };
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
    return { ok: false, version: null, major: null, minor: null, patch: null, findings };
  }

  const major = Number(match[1]);
  const minor = Number(match[2]);
  const patch = Number(match[3]);
  const version = `${major}.${minor}.${patch}`;

  if (compareSemver({ major, minor, patch }, MIN_LEAN_VERSION) < 0) {
    findings.push({
      code: "TOOLCHAIN_TOO_OLD",
      severity: "error",
      line: 1,
      detail: `Version Lean ${version} inferieure au minimum requis (>= 4.20.0).`,
    });
  }

  const vulnerable = VULNERABLE_VERSIONS.get(version);
  if (vulnerable) {
    findings.push({
      code: vulnerable.code,
      severity: "error",
      line: 1,
      detail: vulnerable.detail,
    });
  }

  return {
    ok: findings.length === 0,
    version,
    major,
    minor,
    patch,
    findings,
  };
}

export function scanKernelBypasses(leanSource) {
  const findings = [];
  if (typeof leanSource !== "string" || leanSource.trim() === "") {
    findings.push({
      code: "EMPTY_SOURCE",
      severity: "error",
      line: 1,
      detail: "Source Lean vide ou non textuelle.",
    });
    return { ok: false, findings };
  }

  const stripped = stripCommentsAndStrings(leanSource);

  for (const rule of KERNEL_BYPASS_RULES) {
    rule.regex.lastIndex = 0;
    let match = rule.regex.exec(stripped);
    while (match !== null) {
      findings.push({
        code: rule.code,
        severity: "error",
        line: offsetToLine(stripped, match.index),
        detail: rule.detail,
      });
      match = rule.regex.exec(stripped);
    }
  }

  findings.sort((a, b) => a.line - b.line || a.code.localeCompare(b.code));
  return { ok: findings.length === 0, findings };
}

function updateBracketDepth(ch, depth) {
  if (ch === "(" || ch === "{" || ch === "[") return depth + 1;
  if ((ch === ")" || ch === "}" || ch === "]") && depth > 0) return depth - 1;
  return depth;
}

function findTopLevelColon(text) {
  let depth = 0;
  for (let i = 0; i < text.length; i += 1) {
    const ch = text[i];
    if (depth === 0 && ch === ":") {
      const next = i + 1 < text.length ? text[i + 1] : "";
      if (next !== "=") return i;
    }
    depth = updateBracketDepth(ch, depth);
  }
  return -1;
}

function findTheoremSignatureEnd(stripped, startIdx) {
  let depth = 0;
  for (let i = startIdx; i < stripped.length; i += 1) {
    const ch = stripped[i];
    if (depth === 0) {
      if (ch === ":" && stripped[i + 1] === "=") {
        return i;
      }
      if (
        stripped.startsWith("where", i) &&
        (i === 0 || !/[A-Za-z0-9_']/.test(stripped[i - 1])) &&
        (i + 5 >= stripped.length || !/[A-Za-z0-9_']/.test(stripped[i + 5]))
      ) {
        return i;
      }
    }
    depth = updateBracketDepth(ch, depth);
  }
  return stripped.length;
}

function extractTheorems(stripped) {
  const theorems = [];
  const declRe = /(?<![A-Za-z0-9_'])(?:theorem|lemma)(?![A-Za-z0-9_'])\s+([A-Za-z_][A-Za-z0-9_'.]*)/g;
  let match = declRe.exec(stripped);

  while (match !== null) {
    const name = match[1];
    const line = offsetToLine(stripped, match.index);
    const afterNameIdx = match.index + match[0].length;
    const endIdx = findTheoremSignatureEnd(stripped, afterNameIdx);
    const rawHeader = stripped.slice(afterNameIdx, endIdx);
    const colonIdx = findTopLevelColon(rawHeader);

    if (colonIdx !== -1) {
      theorems.push({
        name,
        line,
        bindersRaw: rawHeader.slice(0, colonIdx).trim(),
        typeRaw: rawHeader.slice(colonIdx + 1).trim(),
        fullSignature: rawHeader.trim(),
      });
    } else {
      theorems.push({
        name,
        line,
        bindersRaw: "",
        typeRaw: rawHeader.trim(),
        fullSignature: rawHeader.trim(),
      });
    }

    match = declRe.exec(stripped);
  }

  return theorems;
}

function extractBinderGroups(text) {
  const groups = [];
  let i = 0;
  while (i < text.length) {
    const open = text[i];
    if (open !== "(" && open !== "{" && open !== "[") {
      i += 1;
      continue;
    }
    const close = open === "(" ? ")" : open === "{" ? "}" : "]";
    let depth = 1;
    let j = i + 1;
    while (j < text.length && depth > 0) {
      if (text[j] === open) depth += 1;
      else if (text[j] === close) depth -= 1;
      j += 1;
    }
    groups.push({ kind: open, content: text.slice(i + 1, j - 1).trim() });
    i = j;
  }
  return groups;
}

function isAllowedBinderForConjecture(group, conjecture) {
  if (group.kind === "[") {
    return false;
  }
  const colonIdx = findTopLevelColon(group.content);
  if (colonIdx === -1) {
    return false;
  }
  const typeExpr = group.content.slice(colonIdx + 1).trim().replace(/\s+/g, " ");
  if (conjecture === "collatz") {
    return NAT_TYPE_RE.test(typeExpr) || SIMPLE_NAT_BOUND_RE.test(typeExpr);
  }
  if (conjecture === "twin_primes") {
    return STRICT_NAT_TYPE_RE.test(typeExpr);
  }
  return false;
}

function splitOuterQuantifierHeader(expr) {
  const trimmed = expr.trim();
  let prefixLen = 0;
  if (trimmed.startsWith("∀")) {
    prefixLen = 1;
  } else if (/^forall(?![A-Za-z0-9_'])/.test(trimmed)) {
    prefixLen = "forall".length;
  } else {
    return null;
  }

  let depth = 0;
  for (let i = prefixLen; i < trimmed.length; i += 1) {
    const ch = trimmed[i];
    if (depth === 0 && ch === ",") {
      return {
        bindersPart: trimmed.slice(prefixLen, i).trim(),
        body: trimmed.slice(i + 1).trim(),
      };
    }
    depth = updateBracketDepth(ch, depth);
  }
  return null;
}

function splitFirstTopLevelArrow(expr) {
  let depth = 0;
  for (let i = 0; i < expr.length; i += 1) {
    const ch = expr[i];
    if (depth === 0) {
      if (ch === "∃" || expr.startsWith("exists", i)) {
        return null;
      }
      if (ch === "→") {
        return {
          antecedent: expr.slice(0, i).trim(),
          consequent: expr.slice(i + 1).trim(),
        };
      }
      if (ch === "-" && expr[i + 1] === ">") {
        return {
          antecedent: expr.slice(0, i).trim(),
          consequent: expr.slice(i + 2).trim(),
        };
      }
    }
    depth = updateBracketDepth(ch, depth);
  }
  return null;
}

function inspectTypePrefixForHiddenHypotheses(typeRaw, conjecture, theoremLine, findings) {
  let cursor = typeRaw.trim();
  let safety = 0;

  while (cursor.length > 0 && safety < 32) {
    safety += 1;
    const forallSplit = splitOuterQuantifierHeader(cursor);
    if (forallSplit) {
      const groups = extractBinderGroups(forallSplit.bindersPart);
      if (groups.length > 0) {
        for (const group of groups) {
          if (!isAllowedBinderForConjecture(group, conjecture)) {
            findings.push({
              code: "HIDDEN_EXTERNAL_HYPOTHESIS",
              severity: "error",
              line: theoremLine,
              detail: `Parametre externe non standard detecte dans le quantificateur de signature : ${group.content}.`,
            });
          }
        }
      } else {
        const fakeGroup = { kind: "(", content: forallSplit.bindersPart };
        if (!isAllowedBinderForConjecture(fakeGroup, conjecture)) {
          findings.push({
            code: "HIDDEN_EXTERNAL_HYPOTHESIS",
            severity: "error",
            line: theoremLine,
            detail: `Parametre externe non standard detecte dans le quantificateur de signature : ${forallSplit.bindersPart}.`,
          });
        }
      }
      cursor = forallSplit.body;
      continue;
    }

    const arrowSplit = splitFirstTopLevelArrow(cursor);
    if (arrowSplit) {
      const normalizedAntecedent = arrowSplit.antecedent.replace(/\s+/g, " ");
      const allowedAntecedent =
        conjecture === "collatz" && SIMPLE_NAT_BOUND_RE.test(normalizedAntecedent);
      if (!allowedAntecedent) {
        findings.push({
          code: "HIDDEN_EXTERNAL_HYPOTHESIS",
          severity: "error",
          line: theoremLine,
          detail: `Hypothese conditionnelle externe detectee en antecedente de signature : ${normalizedAntecedent}.`,
        });
      }
      cursor = arrowSplit.consequent;
      continue;
    }

    break;
  }
}

function selectMainTheorem(theorems, conjecture) {
  if (theorems.length === 0) return null;
  const pattern = conjecture === "collatz" ? /collatz/i : /(?:twin|jumeau)/i;
  const matching = theorems.filter((t) => pattern.test(t.name));
  if (matching.length > 0) {
    return matching[matching.length - 1];
  }
  return theorems[theorems.length - 1];
}

function loadDefaultPinnedStatements() {
  try {
    return JSON.parse(fs.readFileSync(DEFAULT_PINNED_STATEMENTS_PATH, "utf8"));
  } catch {
    return null;
  }
}

export function checkStatementFidelity(leanSource, conjecture, pinnedStatements) {
  const findings = [];
  if (conjecture !== "collatz" && conjecture !== "twin_primes") {
    findings.push({
      code: "UNSUPPORTED_CONJECTURE",
      severity: "error",
      line: 1,
      detail: `Conjecture non supportee : ${String(conjecture)}. Valeurs attendues : collatz, twin_primes.`,
    });
    return { ok: false, mainTheorem: null, findings };
  }

  const resolvedPinned = pinnedStatements ?? loadDefaultPinnedStatements();
  const pinnedEntry = resolvedPinned?.conjectures?.[conjecture];
  if (!pinnedEntry) {
    findings.push({
      code: "PINNED_STATEMENT_MISSING",
      severity: "error",
      line: 1,
      detail: `Enonce epingle introuvable dans pinned-statements pour ${conjecture}.`,
    });
  }

  if (typeof leanSource !== "string" || leanSource.trim() === "") {
    findings.push({
      code: "MISSING_MAIN_THEOREM",
      severity: "error",
      line: 1,
      detail: "Source Lean vide : aucun theoreme principal detecte.",
    });
    return { ok: false, mainTheorem: null, findings };
  }

  const stripped = stripCommentsAndStrings(leanSource);

  const variableRe = /(?:^|[;\n])[ \t]*(?:local[ \t]+|scoped[ \t]+)?variable(?![A-Za-z0-9_'])/g;
  let varMatch = variableRe.exec(stripped);
  while (varMatch !== null) {
    findings.push({
      code: "HIDDEN_EXTERNAL_HYPOTHESIS",
      severity: "error",
      line: offsetToLine(stripped, varMatch.index),
      detail: "Declaration variable (...) detectee : injection possible d'hypotheses implicites.",
    });
    varMatch = variableRe.exec(stripped);
  }

  const theorems = extractTheorems(stripped);
  const mainTheorem = selectMainTheorem(theorems, conjecture);
  if (!mainTheorem) {
    findings.push({
      code: "MISSING_MAIN_THEOREM",
      severity: "error",
      line: 1,
      detail: "Aucun theoreme principal (theorem) trouve dans la source Lean.",
    });
    return { ok: false, mainTheorem: null, findings };
  }

  const topBinders = extractBinderGroups(mainTheorem.bindersRaw);
  for (const group of topBinders) {
    if (!isAllowedBinderForConjecture(group, conjecture)) {
      findings.push({
        code: "HIDDEN_EXTERNAL_HYPOTHESIS",
        severity: "error",
        line: mainTheorem.line,
        detail: `Parametre externe non standard dans la signature de ${mainTheorem.name} : ${group.content}.`,
      });
    }
  }

  inspectTypePrefixForHiddenHypotheses(mainTheorem.typeRaw, conjecture, mainTheorem.line, findings);

  const combinedSig = `${mainTheorem.bindersRaw} : ${mainTheorem.typeRaw}`;
  const hasUniversalBinder = topBinders.some((g) => isAllowedBinderForConjecture(g, conjecture));
  const hasUniversalQuantifier = /∀|\bforall\b/.test(mainTheorem.typeRaw) || hasUniversalBinder;
  const hasExistentialQuantifier = /∃|\bexists\b/.test(mainTheorem.typeRaw);
  const hasSetInfinite = /\b(?:Set\.Infinite|Infinite)\b/.test(mainTheorem.typeRaw);
  const hasNatDomain = /\bNat\b|ℕ|\bPNat\b|ℕ\+/.test(combinedSig);
  const hasStrictNatDomain = /\bNat\b|ℕ/.test(combinedSig);
  const hasPrimePredicate = /\bNat\.Prime\b|\bPrime\b/.test(mainTheorem.typeRaw);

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
        detail: `Domaine Nat attendu dans l'enonce de Collatz (reference : ${pinnedEntry?.domain ?? "N*"}).`,
      });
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
    if (!hasPrimePredicate) {
      findings.push({
        code: "MISSING_PRIMALITY_PREDICATE",
        severity: "error",
        line: mainTheorem.line,
        detail: "Predicat de primalite (Nat.Prime) attendu dans l'enonce des premiers jumeaux.",
      });
    }
  }

  return {
    ok: findings.length === 0,
    mainTheorem: mainTheorem.name,
    findings,
  };
}

export function auditLeanSubmission({ toolchain, source, conjecture, pinnedStatements }) {
  const toolchainRes = checkToolchain(toolchain);
  const bypassRes = scanKernelBypasses(source);
  const fidelityRes = checkStatementFidelity(source, conjecture, pinnedStatements);

  const findings = [
    ...toolchainRes.findings,
    ...bypassRes.findings,
    ...fidelityRes.findings,
  ].map((f) => ({
    code: f.code,
    severity: f.severity,
    line: f.line,
    detail: f.detail,
  }));

  return {
    schema: "discoveria.sas-lean-audit/1",
    ok: findings.every((f) => f.severity !== "error"),
    conjecture: conjecture ?? null,
    toolchain: toolchainRes.version,
    mainTheorem: fidelityRes.mainTheorem,
    findings,
  };
}
