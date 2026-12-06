import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";

const HERE = path.dirname(fileURLToPath(import.meta.url));
export const REPO_ROOT = path.resolve(HERE, "..");

const DEFAULT_DAILY_LIMIT = 10;
const MAX_STEP_LIMIT = 10000;

const FORBIDDEN_KEYS = new Set([
  "statut",
  "verifie",
  "commentaire",
  "comment",
  "free_text",
  "notes",
  "description",
  "message",
  "reason",
  "summary",
]);

const FORBIDDEN_OUTPUT_WORDS_RE = /\b(?:faux|r[eé]fut[eé])\b/i;

export function loadJson(relOrAbsPath) {
  const fullPath = path.isAbsolute(relOrAbsPath)
    ? relOrAbsPath
    : path.join(REPO_ROOT, relOrAbsPath);
  return JSON.parse(fs.readFileSync(fullPath, "utf8"));
}

export function loadDefaultArtifacts() {
  return {
    schema: loadJson("schemas/receipt.v1.schema.json"),
    claimsDoc: loadJson("catalog/claims.json"),
    pinnedDoc: loadJson("catalog/pinned-statements.json"),
    probesDoc: loadJson("calibration/probes.json"),
  };
}

export function canonicalizeCanon1(value) {
  if (value === null) return "null";
  if (typeof value === "boolean") return value ? "true" : "false";
  if (typeof value === "number") {
    if (!Number.isFinite(value)) {
      throw new Error("Non-finite number cannot be canonicalized in canon/1");
    }
    return Object.is(value, -0) ? "0" : JSON.stringify(value);
  }
  if (typeof value === "string") return JSON.stringify(value);
  if (Array.isArray(value)) {
    return `[${value.map((item) => canonicalizeCanon1(item)).join(",")}]`;
  }
  if (typeof value === "object") {
    const keys = Object.keys(value).sort();
    const parts = keys.map((k) => `${JSON.stringify(k)}:${canonicalizeCanon1(value[k])}`);
    return `{${parts.join(",")}}`;
  }
  throw new Error(`Unsupported type in canon/1: ${typeof value}`);
}

export function extractSignableReceiptPayload(receipt) {
  const clone = structuredClone(receipt);
  if (clone && typeof clone === "object" && clone.crypto && typeof clone.crypto === "object") {
    clone.crypto = {
      canon: clone.crypto.canon,
      hash_alg: clone.crypto.hash_alg,
      pq_hash_alg: clone.crypto.pq_hash_alg,
      sig_alg: clone.crypto.sig_alg,
    };
  }
  return clone;
}

export function computeReceiptDigests(receipt) {
  const canonical = canonicalizeCanon1(extractSignableReceiptPayload(receipt));
  const digest_hex = crypto.createHash("sha256").update(canonical, "utf8").digest("hex");
  const pq_digest_hex = crypto.createHash("sha3-256").update(canonical, "utf8").digest("hex");
  return { canonical, digest_hex, pq_digest_hex };
}

export function isValidOrcid(orcid) {
  if (typeof orcid !== "string" || !/^\d{4}-\d{4}-\d{4}-\d{3}[\dX]$/.test(orcid)) {
    return false;
  }
  const digits = orcid.replace(/-/g, "");
  let total = 0;
  for (let i = 0; i < 15; i += 1) {
    total = (total + Number(digits[i])) * 2;
  }
  const remainder = total % 11;
  const result = (12 - remainder) % 11;
  const expected = result === 10 ? "X" : String(result);
  return digits[15] === expected;
}

function scanForbiddenKeys(node, currentPath, errors) {
  if (Array.isArray(node)) {
    for (let i = 0; i < node.length; i += 1) {
      scanForbiddenKeys(node[i], `${currentPath}[${i}]`, errors);
    }
    return;
  }
  if (node && typeof node === "object") {
    for (const [key, val] of Object.entries(node)) {
      if (FORBIDDEN_KEYS.has(key.toLowerCase())) {
        errors.push({
          code: "FORBIDDEN_KEY",
          path: `${currentPath}.${key}`,
          detail: `Cle interdite detectee: ${key}`,
        });
      }
      scanForbiddenKeys(val, `${currentPath}.${key}`, errors);
    }
  }
}

function matchesJsonType(val, expectedType) {
  if (expectedType === "null") return val === null;
  if (expectedType === "boolean") return typeof val === "boolean";
  if (expectedType === "string") return typeof val === "string";
  if (expectedType === "integer") return typeof val === "number" && Number.isInteger(val);
  if (expectedType === "number") return typeof val === "number" && Number.isFinite(val);
  if (expectedType === "array") return Array.isArray(val);
  if (expectedType === "object") return val !== null && typeof val === "object" && !Array.isArray(val);
  return false;
}

export function validateAgainstSchema(value, schemaNode, jsonPath = "$", errors = []) {
  if (!schemaNode || typeof schemaNode !== "object") return errors;

  if (schemaNode.not && Array.isArray(schemaNode.not.anyOf)) {
    for (const forbiddenBranch of schemaNode.not.anyOf) {
      if (Array.isArray(forbiddenBranch.required) && value && typeof value === "object") {
        const allPresent = forbiddenBranch.required.every((k) =>
          Object.prototype.hasOwnProperty.call(value, k)
        );
        if (allPresent) {
          errors.push({
            code: "SCHEMA_FORBIDDEN_SHAPE",
            path: jsonPath,
            detail: `Propriete interdite par le schema: ${forbiddenBranch.required.join(",")}`,
          });
        }
      }
    }
  }

  if (schemaNode.type !== undefined) {
    const allowedTypes = Array.isArray(schemaNode.type) ? schemaNode.type : [schemaNode.type];
    if (!allowedTypes.some((t) => matchesJsonType(value, t))) {
      errors.push({
        code: "SCHEMA_TYPE",
        path: jsonPath,
        detail: `Type attendu ${allowedTypes.join("|")}`,
      });
      return errors;
    }
  }

  if (schemaNode.const !== undefined && value !== schemaNode.const) {
    errors.push({
      code: "SCHEMA_CONST",
      path: jsonPath,
      detail: `Valeur attendue ${String(schemaNode.const)}`,
    });
  }

  if (Array.isArray(schemaNode.enum) && !schemaNode.enum.includes(value)) {
    errors.push({
      code: "SCHEMA_ENUM",
      path: jsonPath,
      detail: `Valeur absente de l'enumeration autorisee`,
    });
  }

  if (typeof value === "string" && schemaNode.pattern) {
    const re = new RegExp(schemaNode.pattern);
    if (!re.test(value)) {
      errors.push({
        code: "SCHEMA_PATTERN",
        path: jsonPath,
        detail: `Format invalide pour ${jsonPath}`,
      });
    }
  }

  if (typeof value === "number") {
    if (schemaNode.minimum !== undefined && value < schemaNode.minimum) {
      errors.push({
        code: "SCHEMA_MINIMUM",
        path: jsonPath,
        detail: `Valeur inferieure au minimum ${schemaNode.minimum}`,
      });
    }
    if (schemaNode.maximum !== undefined && value > schemaNode.maximum) {
      errors.push({
        code: "SCHEMA_MAXIMUM",
        path: jsonPath,
        detail: `Valeur superieure au maximum ${schemaNode.maximum}`,
      });
    }
  }

  if (Array.isArray(value)) {
    if (schemaNode.minItems !== undefined && value.length < schemaNode.minItems) {
      errors.push({
        code: "SCHEMA_MIN_ITEMS",
        path: jsonPath,
        detail: `Nombre d'elements inferieur a ${schemaNode.minItems}`,
      });
    }
    if (schemaNode.maxItems !== undefined && value.length > schemaNode.maxItems) {
      errors.push({
        code: "SCHEMA_MAX_ITEMS",
        path: jsonPath,
        detail: `Nombre d'elements superieur a ${schemaNode.maxItems}`,
      });
    }
    if (schemaNode.items) {
      for (let i = 0; i < value.length; i += 1) {
        validateAgainstSchema(value[i], schemaNode.items, `${jsonPath}[${i}]`, errors);
      }
    }
  }

  if (value !== null && typeof value === "object" && !Array.isArray(value)) {
    const props = schemaNode.properties ?? {};
    if (Array.isArray(schemaNode.required)) {
      for (const reqKey of schemaNode.required) {
        if (!Object.prototype.hasOwnProperty.call(value, reqKey)) {
          errors.push({
            code: "SCHEMA_REQUIRED",
            path: `${jsonPath}.${reqKey}`,
            detail: `Cle obligatoire manquante: ${reqKey}`,
          });
        }
      }
    }
    for (const [k, v] of Object.entries(value)) {
      if (Object.prototype.hasOwnProperty.call(props, k)) {
        validateAgainstSchema(v, props[k], `${jsonPath}.${k}`, errors);
      } else if (schemaNode.additionalProperties === false) {
        errors.push({
          code: "SCHEMA_ADDITIONAL_PROPERTY",
          path: `${jsonPath}.${k}`,
          detail: `Cle non autorisee par le schema strict: ${k}`,
        });
      }
    }
  }

  return errors;
}

export function gcdBigInt(a, b) {
  let x = a < 0n ? -a : a;
  let y = b < 0n ? -b : b;
  while (y !== 0n) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x;
}

function modPow(base, exp, mod) {
  let result = 1n;
  let b = ((base % mod) + mod) % mod;
  let e = exp;
  while (e > 0n) {
    if ((e & 1n) === 1n) result = (result * b) % mod;
    e >>= 1n;
    b = (b * b) % mod;
  }
  return result;
}

// Deterministe jusqu'a 2^64 (bases SPRP connues) + crible petits facteurs, suffisant pour BigInt < 2^64 et fiable au-dela avec 12 bases.
export function isPrimeBigInt(n) {
  if (typeof n !== "bigint") n = BigInt(n);
  if (n < 2n) return false;
  const smallPrimes = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n];
  for (const p of smallPrimes) {
    if (n === p) return true;
    if (n % p === 0n) return false;
  }
  let d = n - 1n;
  let s = 0n;
  while ((d & 1n) === 0n) {
    d >>= 1n;
    s += 1n;
  }
  const bases = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n];
  for (const a of bases) {
    if (a >= n) continue;
    let x = modPow(a, d, n);
    if (x === 1n || x === n - 1n) continue;
    let composite = true;
    for (let r = 1n; r < s; r += 1n) {
      x = (x * x) % n;
      if (x === n - 1n) {
        composite = false;
        break;
      }
    }
    if (composite) return false;
  }
  return true;
}

function collatzStep(n, mapName) {
  if (n % 2n === 0n) return { next: n / 2n, isOdd: false };
  const mult = mapName === "5n+1" ? 5n : 3n;
  return { next: mult * n + 1n, isOdd: true };
}

function simulateCycleOrSteps(n0, mapName, maxSteps, fixedSteps) {
  let cur = n0;
  let oddSteps = 0;
  let evenSteps = 0;
  let totalSteps = 0;
  let returned = false;
  let hitOne = false;
  const limit = fixedSteps !== undefined ? fixedSteps : maxSteps;

  for (let i = 0; i < limit; i += 1) {
    const step = collatzStep(cur, mapName);
    cur = step.next;
    if (step.isOdd) oddSteps += 1;
    else evenSteps += 1;
    totalSteps += 1;
    if (cur === 1n) hitOne = true;
    if (fixedSteps === undefined && cur === n0) {
      returned = true;
      break;
    }
  }

  return {
    returned,
    hitOne,
    finalValue: cur,
    oddSteps,
    evenSteps,
    totalSteps,
  };
}

function countConsecutiveV2Eq1(n0) {
  let cur = n0;
  if (cur % 2n === 0n) return { error: "n doit etre impair pour le controle mod 8 / v2" };
  let firstVal = 3n * cur + 1n;
  let firstV2 = 0;
  while (firstVal % 2n === 0n) {
    firstVal /= 2n;
    firstV2 += 1;
  }
  const firstNextOdd = firstVal;
  const firstMod8 = ((firstNextOdd % 8n) + 8n) % 8n;

  let consecutive = 0;
  let iter = n0;
  for (let i = 0; i < 1000; i += 1) {
    let val = 3n * iter + 1n;
    let v2 = 0;
    while (val % 2n === 0n) {
      val /= 2n;
      v2 += 1;
    }
    if (v2 === 1) {
      consecutive += 1;
      iter = val;
    } else {
      break;
    }
  }

  return {
    firstNextOdd,
    firstMod8,
    firstV2,
    consecutiveV2Eq1: consecutive,
  };
}

export function replayWitness(witness, conjecture) {
  const { kind, inputs, expected_output } = witness;

  if (kind === "arithmetic_example") {
    if (conjecture !== "collatz") {
      return { ok: false, code: "WITNESS_CONJECTURE_MISMATCH", detail: "arithmetic_example reserve a collatz" };
    }
    if (!inputs.map || inputs.n === undefined) {
      return { ok: false, code: "WITNESS_MISSING_INPUTS", detail: "map et n obligatoires pour arithmetic_example" };
    }
    const n0 = BigInt(inputs.n);

    if (
      expected_output.next_odd !== undefined ||
      expected_output.next_odd_mod8 !== undefined ||
      expected_output.consecutive_v2_1_steps !== undefined
    ) {
      if (inputs.map !== "3n+1") {
        return { ok: false, code: "WITNESS_INVALID_MAP", detail: "Controle mod 8 exige map 3n+1" };
      }
      const mod8Res = countConsecutiveV2Eq1(n0);
      if (mod8Res.error) {
        return { ok: false, code: "WITNESS_REPLAY_ERROR", detail: mod8Res.error };
      }
      if (expected_output.next_odd !== undefined && BigInt(expected_output.next_odd) !== mod8Res.firstNextOdd) {
        return {
          ok: false,
          code: "WITNESS_MISMATCH",
          detail: `next_odd attendu ${expected_output.next_odd}, calcule ${mod8Res.firstNextOdd}`,
        };
      }
      if (
        expected_output.next_odd_mod8 !== undefined &&
        BigInt(expected_output.next_odd_mod8) !== mod8Res.firstMod8
      ) {
        return {
          ok: false,
          code: "WITNESS_MISMATCH",
          detail: `next_odd_mod8 attendu ${expected_output.next_odd_mod8}, calcule ${mod8Res.firstMod8}`,
        };
      }
      if (
        expected_output.consecutive_v2_1_steps !== undefined &&
        expected_output.consecutive_v2_1_steps !== mod8Res.consecutiveV2Eq1
      ) {
        return {
          ok: false,
          code: "WITNESS_MISMATCH",
          detail: `consecutive_v2_1_steps attendu ${expected_output.consecutive_v2_1_steps}, calcule ${mod8Res.consecutiveV2Eq1}`,
        };
      }
      return { ok: true };
    }

    const fixedSteps = inputs.steps !== undefined ? inputs.steps : undefined;
    const maxSteps = inputs.max_steps ?? 1000;
    if (maxSteps > MAX_STEP_LIMIT || (fixedSteps !== undefined && fixedSteps > MAX_STEP_LIMIT)) {
      return { ok: false, code: "WITNESS_STEP_LIMIT", detail: "Limite de pas depassee" };
    }
    const sim = simulateCycleOrSteps(n0, inputs.map, maxSteps, fixedSteps);

    if (expected_output.returns_to_start !== undefined && expected_output.returns_to_start !== sim.returned) {
      return {
        ok: false,
        code: "WITNESS_MISMATCH",
        detail: `returns_to_start attendu ${expected_output.returns_to_start}, calcule ${sim.returned}`,
      };
    }
    if (expected_output.cycle_len !== undefined) {
      if (!sim.returned || expected_output.cycle_len !== sim.totalSteps) {
        return {
          ok: false,
          code: "WITNESS_MISMATCH",
          detail: `cycle_len attendu ${expected_output.cycle_len}, calcule returned=${sim.returned} total=${sim.totalSteps}`,
        };
      }
    }
    if (expected_output.total_steps !== undefined && expected_output.total_steps !== sim.totalSteps) {
      return {
        ok: false,
        code: "WITNESS_MISMATCH",
        detail: `total_steps attendu ${expected_output.total_steps}, calcule ${sim.totalSteps}`,
      };
    }
    if (expected_output.odd_steps !== undefined && expected_output.odd_steps !== sim.oddSteps) {
      return {
        ok: false,
        code: "WITNESS_MISMATCH",
        detail: `odd_steps attendu ${expected_output.odd_steps}, calcule ${sim.oddSteps}`,
      };
    }
    if (expected_output.even_steps !== undefined && expected_output.even_steps !== sim.evenSteps) {
      return {
        ok: false,
        code: "WITNESS_MISMATCH",
        detail: `even_steps attendu ${expected_output.even_steps}, calcule ${sim.evenSteps}`,
      };
    }
    if (expected_output.odd_even_ratio_num !== undefined || expected_output.odd_even_ratio_den !== undefined) {
      if (sim.evenSteps === 0) {
        return { ok: false, code: "WITNESS_MISMATCH", detail: "even_steps nul" };
      }
      const g = gcdBigInt(BigInt(sim.oddSteps), BigInt(sim.evenSteps));
      const num = BigInt(sim.oddSteps) / g;
      const den = BigInt(sim.evenSteps) / g;
      if (
        BigInt(expected_output.odd_even_ratio_num ?? -1) !== num ||
        BigInt(expected_output.odd_even_ratio_den ?? -1) !== den
      ) {
        return {
          ok: false,
          code: "WITNESS_MISMATCH",
          detail: `ratio attendu ${expected_output.odd_even_ratio_num}/${expected_output.odd_even_ratio_den}, calcule ${num}/${den}`,
        };
      }
    }
    if (expected_output.reached !== undefined && BigInt(expected_output.reached) !== sim.finalValue) {
      return {
        ok: false,
        code: "WITNESS_MISMATCH",
        detail: `reached attendu ${expected_output.reached}, calcule ${sim.finalValue}`,
      };
    }
    if (expected_output.diverges_or_exceeds === true) {
      if (sim.hitOne || sim.returned || sim.finalValue <= n0) {
        return {
          ok: false,
          code: "WITNESS_MISMATCH",
          detail: `Non-croissance observee sur ${inputs.map} n=${n0}: final=${sim.finalValue}`,
        };
      }
    }
    return { ok: true };
  }

  if (kind === "mod30_admissibility") {
    if (conjecture !== "twin_primes") {
      return { ok: false, code: "WITNESS_CONJECTURE_MISMATCH", detail: "mod30_admissibility reserve a twin_primes" };
    }
    if (!inputs.modulus || !inputs.pair_a || !inputs.pair_b) {
      return { ok: false, code: "WITNESS_MISSING_INPUTS", detail: "modulus, pair_a et pair_b obligatoires" };
    }
    const mod = BigInt(inputs.modulus);
    const a1 = BigInt(inputs.pair_a[0]);
    const a2 = BigInt(inputs.pair_a[1]);
    const b1 = BigInt(inputs.pair_b[0]);
    const b2 = BigInt(inputs.pair_b[1]);

    if (a2 - a1 !== 2n || b2 - b1 !== 2n) {
      return { ok: false, code: "WITNESS_MISMATCH", detail: "Les deux paires doivent avoir un ecart exact de 2" };
    }
    if (gcdBigInt(a1, mod) !== 1n || gcdBigInt(a2, mod) !== 1n) {
      return { ok: false, code: "WITNESS_MISMATCH", detail: "pair_a doit etre copremiere au module" };
    }
    if (a1 % mod !== b1 % mod || a2 % mod !== b2 % mod) {
      return { ok: false, code: "WITNESS_MISMATCH", detail: "pair_a et pair_b doivent partager les memes residus modulo" };
    }

    const aMod = [Number(a1 % mod), Number(a2 % mod)];
    const bMod = [Number(b1 % mod), Number(b2 % mod)];
    if (
      expected_output.pair_a_mod &&
      (expected_output.pair_a_mod[0] !== aMod[0] || expected_output.pair_a_mod[1] !== aMod[1])
    ) {
      return { ok: false, code: "WITNESS_MISMATCH", detail: "pair_a_mod incoherent" };
    }
    if (
      expected_output.pair_b_mod &&
      (expected_output.pair_b_mod[0] !== bMod[0] || expected_output.pair_b_mod[1] !== bMod[1])
    ) {
      return { ok: false, code: "WITNESS_MISMATCH", detail: "pair_b_mod incoherent" };
    }

    const aPrime = isPrimeBigInt(a1) && isPrimeBigInt(a2);
    const bPrime = isPrimeBigInt(b1) && isPrimeBigInt(b2);
    if (expected_output.pair_a_both_prime !== undefined && expected_output.pair_a_both_prime !== aPrime) {
      return { ok: false, code: "WITNESS_MISMATCH", detail: `pair_a_both_prime calcule=${aPrime}` };
    }
    if (expected_output.pair_b_both_prime !== undefined && expected_output.pair_b_both_prime !== bPrime) {
      return { ok: false, code: "WITNESS_MISMATCH", detail: `pair_b_both_prime calcule=${bPrime}` };
    }
    if (expected_output.composite_factor !== undefined) {
      const f = BigInt(expected_output.composite_factor);
      const dividesB1 = f > 1n && f < b1 && b1 % f === 0n;
      const dividesB2 = f > 1n && f < b2 && b2 % f === 0n;
      if (!dividesB1 && !dividesB2) {
        return { ok: false, code: "WITNESS_MISMATCH", detail: `composite_factor ${f} ne divise aucun element de pair_b` };
      }
    }
    return { ok: true };
  }

  if (kind === "collatz_splice") {
    if (conjecture !== "collatz") {
      return { ok: false, code: "WITNESS_CONJECTURE_MISMATCH", detail: "collatz_splice reserve a collatz" };
    }
    if (
      !inputs.map ||
      inputs.start === undefined ||
      inputs.segment_a_steps === undefined ||
      inputs.boundary_value === undefined ||
      inputs.segment_b_steps === undefined
    ) {
      return { ok: false, code: "WITNESS_MISSING_INPUTS", detail: "Parametres collatz_splice incomplets" };
    }
    let cur = BigInt(inputs.start);
    for (let i = 0; i < inputs.segment_a_steps; i += 1) {
      cur = collatzStep(cur, inputs.map).next;
    }
    const boundaryMatches = cur === BigInt(inputs.boundary_value);
    if (expected_output.boundary_matches !== true || !boundaryMatches) {
      return {
        ok: false,
        code: "WITNESS_SPLICE_MISMATCH",
        detail: `Raccord frontiere attendu ${inputs.boundary_value}, calcule ${cur}`,
      };
    }
    for (let i = 0; i < inputs.segment_b_steps; i += 1) {
      cur = collatzStep(cur, inputs.map).next;
    }
    if (expected_output.end_value === undefined || BigInt(expected_output.end_value) !== cur) {
      return {
        ok: false,
        code: "WITNESS_SPLICE_MISMATCH",
        detail: `end_value attendu ${expected_output.end_value}, calcule ${cur}`,
      };
    }
    return { ok: true };
  }

  if (kind === "twin_splice") {
    if (conjecture !== "twin_primes") {
      return { ok: false, code: "WITNESS_CONJECTURE_MISMATCH", detail: "twin_splice reserve a twin_primes" };
    }
    if (!inputs.interval_a || !inputs.interval_b || !inputs.boundary_pair) {
      return { ok: false, code: "WITNESS_MISSING_INPUTS", detail: "Parametres twin_splice incomplets" };
    }
    const [a1, a2] = inputs.interval_a.map(BigInt);
    const [b1, b2] = inputs.interval_b.map(BigInt);
    const [p, q] = inputs.boundary_pair.map(BigInt);
    if (a1 > a2 || b1 > b2 || b1 > a2 + 2n) {
      return { ok: false, code: "WITNESS_SPLICE_MISMATCH", detail: "Intervalles disjoints sans raccord valide" };
    }
    if (p < a1 || q > b2 || p > a2 || q < b1) {
      return { ok: false, code: "WITNESS_SPLICE_MISMATCH", detail: "La paire frontiere ne raccorde pas interval_a et interval_b" };
    }
    const gap = q - p;
    if (expected_output.gap !== 2 || gap !== 2n) {
      return { ok: false, code: "WITNESS_SPLICE_MISMATCH", detail: `Ecart attendu 2, calcule ${gap}` };
    }
    const bothPrime = isPrimeBigInt(p) && isPrimeBigInt(q);
    if (expected_output.both_prime !== true || !bothPrime) {
      return { ok: false, code: "WITNESS_SPLICE_MISMATCH", detail: `Primalite jumeaux echouee sur (${p}, ${q})` };
    }
    return { ok: true };
  }

  if (kind === "citation_record" || kind === "statement_scope") {
    if (inputs.source_url !== undefined) {
      if (/[<>'"`\s]/.test(inputs.source_url)) {
        return { ok: false, code: "WITNESS_UNSAFE_URL", detail: "Caracteres interdits dans source_url" };
      }
    }
    return { ok: true };
  }

  return { ok: false, code: "WITNESS_UNKNOWN_KIND", detail: `Kind inconnu: ${kind}` };
}

export function normalizeActorKey(actor) {
  if (actor.orcid) return `orcid:${actor.orcid}`;
  return actor.id;
}

export function verifyAgentCalibration(agentMeta, probesDoc) {
  if (!agentMeta || !agentMeta.calibration) {
    return { ok: false, score: 0, total: probesDoc.total_active, code: "AGENT_CALIBRATION_MISSING" };
  }
  const { probes_version, responses } = agentMeta.calibration;
  if (probes_version !== probesDoc.version) {
    return { ok: false, score: 0, total: probesDoc.total_active, code: "AGENT_PROBES_VERSION_MISMATCH" };
  }

  const probeMap = new Map(probesDoc.active_probes.map((p) => [p.probe_id, p]));
  const seen = new Set();
  let score = 0;

  for (const resp of responses) {
    if (seen.has(resp.probe_id)) {
      return { ok: false, score, total: probesDoc.total_active, code: "AGENT_CALIBRATION_DUPLICATE_PROBE" };
    }
    seen.add(resp.probe_id);
    const probe = probeMap.get(resp.probe_id);
    if (!probe) {
      return { ok: false, score, total: probesDoc.total_active, code: "AGENT_CALIBRATION_UNKNOWN_PROBE" };
    }
    const candidateHash = crypto
      .createHash("sha256")
      .update(`${probe.salt}:${probe.probe_id}:${resp.closed_answer_code}`, "utf8")
      .digest("hex");
    if (candidateHash === probe.expected_salted_sha256) {
      score += 1;
    }
  }

  const minPass = probesDoc.min_pass ?? 5;
  if (score < minPass) {
    return {
      ok: false,
      score,
      total: probesDoc.total_active,
      code: "AGENT_CALIBRATION_FAILED",
      detail: `Calibration insuffisante (${score}/${probesDoc.total_active}, seuil ${minPass})`,
    };
  }
  return { ok: true, score, total: probesDoc.total_active };
}

export function deriveStatus(receiptsForCheck) {
  if (!Array.isArray(receiptsForCheck) || receiptsForCheck.length === 0) {
    return "aucun constat enregistre";
  }

  // Deduplication stricte anti-auto-certification par acteur normalise / ORCID
  const uniqueActors = new Map();
  const distinctOrcids = new Set();

  for (const r of receiptsForCheck) {
    if (!r || !r.actor) continue;
    const key = normalizeActorKey(r.actor);
    if (!uniqueActors.has(key)) {
      uniqueActors.set(key, r);
    }
    if (r.actor.orcid && isValidOrcid(r.actor.orcid)) {
      distinctOrcids.add(r.actor.orcid);
    }
  }

  if (distinctOrcids.size >= 2) {
    return "v\u00e9rifi\u00e9 (2 ORCID)";
  }
  if (uniqueActors.size >= 2) {
    return "concordant \u00b7 ind\u00e9pendance non v\u00e9rifi\u00e9e \u00b7 en attente de 2 scientifiques ORCID";
  }
  return "constat m\u00e9canique enregistr\u00e9 \u00b7 en attente de 2 scientifiques ORCID";
}

export function validateReceipt(receipt, options = {}) {
  const {
    artifacts = loadDefaultArtifacts(),
    existingReceipts = [],
    githubPrAuthor = process.env.GITHUB_PR_AUTHOR || null,
    dailyLimit = DEFAULT_DAILY_LIMIT,
  } = options;

  const errors = [];

  if (!receipt || typeof receipt !== "object" || Array.isArray(receipt)) {
    return {
      ok: false,
      errors: [{ code: "INVALID_JSON_OBJECT", path: "$", detail: "Le recu doit etre un objet JSON" }],
    };
  }

  scanForbiddenKeys(receipt, "$", errors);
  validateAgainstSchema(receipt, artifacts.schema, "$", errors);

  if (errors.length > 0) {
    return { ok: false, errors };
  }

  // 1. Coherence claim_id + conjecture dans catalog/claims.json
  const claim = artifacts.claimsDoc.claims.find((c) => c.claim_id === receipt.claim_id);
  if (!claim) {
    errors.push({
      code: "UNKNOWN_CLAIM_ID",
      path: "$.claim_id",
      detail: `claim_id absent de catalog/claims.json: ${receipt.claim_id}`,
    });
  } else if (claim.conjecture !== receipt.conjecture) {
    errors.push({
      code: "CONJECTURE_MISMATCH",
      path: "$.conjecture",
      detail: `Conjecture attendue ${claim.conjecture} pour ${receipt.claim_id}`,
    });
  }

  // 2. Controle ORCID & coherence acteur
  const { actor } = receipt;
  if (actor.orcid !== null && !isValidOrcid(actor.orcid)) {
    errors.push({
      code: "INVALID_ORCID_CHECKSUM",
      path: "$.actor.orcid",
      detail: `ORCID invalide (cle ISO 7064 Mod 11-2): ${actor.orcid}`,
    });
  }
  if (actor.kind === "human_orcid") {
    if (!actor.orcid || actor.id !== `orcid:${actor.orcid}` || actor.agent_meta !== null) {
      errors.push({
        code: "ACTOR_ORCID_INCONSISTENT",
        path: "$.actor",
        detail: "human_orcid exige orcid valide, id=orcid:<orcid> et agent_meta=null",
      });
    }
  } else if (actor.kind === "human_pseudonym") {
    if (!actor.id.startsWith("github:") || actor.orcid !== null || actor.agent_meta !== null) {
      errors.push({
        code: "ACTOR_PSEUDONYM_INCONSISTENT",
        path: "$.actor",
        detail: "human_pseudonym exige id=github:<login>, orcid=null et agent_meta=null",
      });
    }
    if (githubPrAuthor && actor.id !== `github:${githubPrAuthor}`) {
      errors.push({
        code: "GITHUB_PR_AUTHOR_MISMATCH",
        path: "$.actor.id",
        detail: `actor.id doit correspondre a GITHUB_PR_AUTHOR (${githubPrAuthor})`,
      });
    }
  } else if (actor.kind === "agent") {
    if (!actor.id.startsWith("agent:") || actor.orcid !== null || actor.agent_meta === null) {
      errors.push({
        code: "ACTOR_AGENT_INCONSISTENT",
        path: "$.actor",
        detail: "agent exige id=agent:<nom>, orcid=null et agent_meta non nul",
      });
    } else {
      const cal = verifyAgentCalibration(actor.agent_meta, artifacts.probesDoc);
      if (!cal.ok) {
        errors.push({
          code: cal.code,
          path: "$.actor.agent_meta.calibration",
          detail: cal.detail ?? "Echec de calibration sur calibration/probes.json",
        });
      }
    }
  }

  // 3. Verification empreintes crypto canon/1 (sha256 + sha3-256) et sig_alg
  const expectedDigests = computeReceiptDigests(receipt);
  if (receipt.crypto.digest_hex !== expectedDigests.digest_hex) {
    errors.push({
      code: "CRYPTO_SHA256_MISMATCH",
      path: "$.crypto.digest_hex",
      detail: "Empreinte sha256 canon/1 non concordante",
    });
  }
  if (receipt.crypto.pq_digest_hex !== expectedDigests.pq_digest_hex) {
    errors.push({
      code: "CRYPTO_SHA3_256_MISMATCH",
      path: "$.crypto.pq_digest_hex",
      detail: "Empreinte sha3-256 canon/1 non concordante",
    });
  }
  if (receipt.crypto.sig_alg !== "none" && !receipt.crypto.sig_b64) {
    errors.push({
      code: "CRYPTO_SIGNATURE_MISSING",
      path: "$.crypto.sig_b64",
      detail: `sig_b64 obligatoire lorsque sig_alg=${receipt.crypto.sig_alg}`,
    });
  }

  // 4. Plafond quotidien <= 10 recus/jour/acteur
  const actorKey = normalizeActorKey(actor);
  const utcDay = receipt.created_at.slice(0, 10);
  const sameDayCount = existingReceipts.filter(
    (r) => r && r.actor && normalizeActorKey(r.actor) === actorKey && r.created_at?.slice(0, 10) === utcDay
  ).length;
  if (sameDayCount >= dailyLimit) {
    errors.push({
      code: "DAILY_QUOTA_EXCEEDED",
      path: "$.created_at",
      detail: `Plafond quotidien depasse pour ${actorKey} le ${utcDay} (${sameDayCount}/${dailyLimit})`,
    });
  }

  // 5. Anti-auto-certification : un meme acteur/ORCID ne peut deposer qu'une fois sur (claim_id, check_type)
  const duplicateActorCheck = existingReceipts.some(
    (r) =>
      r &&
      r.actor &&
      r.claim_id === receipt.claim_id &&
      r.check_type === receipt.check_type &&
      (normalizeActorKey(r.actor) === actorKey ||
        (actor.orcid !== null && r.actor.orcid === actor.orcid) ||
        r.actor.id === actor.id)
  );
  if (duplicateActorCheck) {
    errors.push({
      code: "SELF_CERTIFICATION_DUPLICATE",
      path: "$.actor",
      detail: `Doublon d'acteur/ORCID interdit sur (${receipt.claim_id}, ${receipt.check_type})`,
    });
  }

  // 6. Rejeu mecanique exact BigInt du temoin
  const replay = replayWitness(receipt.witness, receipt.conjecture);
  if (!replay.ok) {
    errors.push({
      code: replay.code,
      path: "$.witness",
      detail: replay.detail,
    });
  }

  // Garde de neutralite sur tous nos messages internes
  for (const err of errors) {
    if (FORBIDDEN_OUTPUT_WORDS_RE.test(err.detail)) {
      throw new Error(`Violation interne de neutralite dans le message d'erreur: ${err.detail}`);
    }
  }

  return {
    ok: errors.length === 0,
    errors,
    claim_accessibility: claim?.accessibility ?? null,
    derived_status_alone: errors.length === 0 ? deriveStatus([receipt]) : null,
  };
}

function collectJsonFiles(dirPath) {
  if (!fs.existsSync(dirPath)) return [];
  const results = [];
  for (const entry of fs.readdirSync(dirPath, { withFileTypes: true })) {
    const full = path.join(dirPath, entry.name);
    if (entry.isDirectory()) results.push(...collectJsonFiles(full));
    else if (entry.isFile() && entry.name.endsWith(".json")) results.push(full);
  }
  return results;
}

function checkCatalogIntegrity(artifacts) {
  const issues = [];
  if (artifacts.claimsDoc.claims.length !== 20) {
    issues.push(`Attendu 20 affirmations dans catalog/claims.json, trouve ${artifacts.claimsDoc.claims.length}`);
  }
  if (artifacts.probesDoc.active_probes.length !== 6) {
    issues.push(`Attendu 6 preuves-tests actives dans calibration/probes.json, trouve ${artifacts.probesDoc.active_probes.length}`);
  }
  const claimIds = new Set(artifacts.claimsDoc.claims.map((c) => c.claim_id));
  for (const probe of [...artifacts.probesDoc.active_probes, ...(artifacts.probesDoc.reserve_probes ?? [])]) {
    if (!claimIds.has(probe.claim_id)) {
      issues.push(`Probe ${probe.probe_id} reference claim_id inconnu ${probe.claim_id}`);
    }
  }
  return issues;
}

function runCli() {
  const args = process.argv.slice(2);
  const artifacts = loadDefaultArtifacts();

  if (args.includes("--check-catalog")) {
    const issues = checkCatalogIntegrity(artifacts);
    if (issues.length > 0) {
      for (const issue of issues) console.error(issue);
      process.exit(1);
    }
    console.log("OK: catalog (20 claims), pinned-statements, calibration probes (6+1) et schema valides.");
    return;
  }

  let existingDir = null;
  const files = [];
  for (let i = 0; i < args.length; i += 1) {
    if (args[i] === "--existing-dir" && args[i + 1]) {
      existingDir = args[i + 1];
      i += 1;
    } else if (args[i] === "--") {
      files.push(...args.slice(i + 1));
      break;
    } else {
      files.push(args[i]);
    }
  }

  const existingReceipts = [];
  if (existingDir) {
    for (const f of collectJsonFiles(path.resolve(REPO_ROOT, existingDir))) {
      existingReceipts.push(JSON.parse(fs.readFileSync(f, "utf8")));
    }
  }

  let hasError = false;
  for (const file of files) {
    const abs = path.resolve(REPO_ROOT, file);
    const data = JSON.parse(fs.readFileSync(abs, "utf8"));
    const res = validateReceipt(data, { artifacts, existingReceipts });
    if (!res.ok) {
      hasError = true;
      console.error(`FAIL ${file}:`);
      for (const err of res.errors) {
        console.error(`  - [${err.code}] ${err.path}: ${err.detail}`);
      }
    } else {
      console.log(`PASS ${file} (${res.derived_status_alone})`);
      existingReceipts.push(data);
    }
  }

  if (hasError) process.exit(1);
}

const isMain = process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);
if (isMain) {
  runCli();
}
