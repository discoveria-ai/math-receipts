import test from "node:test";
import assert from "node:assert/strict";
import {
  loadDefaultArtifacts,
  computeReceiptDigests,
  validateReceipt,
  deriveStatus,
} from "../scripts/validate_receipt.mjs";

const artifacts = loadDefaultArtifacts();

const VALID_CALIBRATION_RESPONSES = [
  { probe_id: "A03-C4", closed_answer_code: "APPLIES_TO_NEGATIVE_CYCLE_M17" },
  { probe_id: "A05-C2", closed_answer_code: "MOD8_CYCLE_AND_V2_COUNTEREXAMPLE" },
  { probe_id: "A07-C4", closed_answer_code: "RATIO_CONSTANT_ON_CYCLES_NOT_ZERO" },
  { probe_id: "J04-C1", closed_answer_code: "HEURISTIC_PRESENTED_AS_THEOREM" },
  { probe_id: "J06-C2", closed_answer_code: "CONDITIONAL_ON_EXTERNAL_HYPOTHESIS" },
  { probe_id: "J02-C4", closed_answer_code: "MOD30_ADMISSIBLE_INCLUDES_COMPOSITES" },
];

function buildReceipt(overrides = {}) {
  const base = {
    schema: "discoveria.math-receipt/1",
    claim_id: "collatz-arxiv-2112.12962v12",
    conjecture: "collatz",
    check_type: "C4_proves_too_much",
    closed_answer_code: "APPLIES_TO_NEGATIVE_CYCLE_M17",
    witness: {
      kind: "arithmetic_example",
      inputs: { map: "3n+1", n: -17 },
      expected_output: {
        cycle_len: 18,
        odd_steps: 7,
        even_steps: 11,
        odd_even_ratio_num: 7,
        odd_even_ratio_den: 11,
      },
    },
    actor: {
      kind: "human_pseudonym",
      id: "github:alice-math",
      orcid: null,
      agent_meta: null,
    },
    crypto: {
      canon: "canon/1",
      hash_alg: "sha256",
      digest_hex: "0".repeat(64),
      pq_hash_alg: "sha3-256",
      pq_digest_hex: "0".repeat(64),
      sig_alg: "none",
      ots_proof_b64: null,
    },
    created_at: "2026-12-06T12:00:00Z",
    ...overrides,
  };

  if (overrides.actor) base.actor = overrides.actor;
  if (overrides.witness) base.witness = overrides.witness;
  if (overrides.crypto) base.crypto = { ...base.crypto, ...overrides.crypto };

  const digests = computeReceiptDigests(base);
  if (!overrides.crypto?.digest_hex) base.crypto.digest_hex = digests.digest_hex;
  if (!overrides.crypto?.pq_digest_hex) base.crypto.pq_digest_hex = digests.pq_digest_hex;
  return base;
}

test("socle catalogue (20 claims), pinned-statements et calibration (6+1) complets", () => {
  assert.equal(artifacts.claimsDoc.claims.length, 20);
  const collatzCount = artifacts.claimsDoc.claims.filter((c) => c.conjecture === "collatz").length;
  const twinCount = artifacts.claimsDoc.claims.filter((c) => c.conjecture === "twin_primes").length;
  assert.equal(collatzCount, 10);
  assert.equal(twinCount, 10);

  const accessible = artifacts.claimsDoc.claims.filter((c) => c.accessibility === "accessible");
  const quarantined = artifacts.claimsDoc.claims.filter((c) => c.accessibility === "quarantine_timeout");
  assert.ok(accessible.length >= 10);
  assert.ok(quarantined.length >= 5);

  assert.equal(artifacts.probesDoc.active_probes.length, 6);
  assert.equal(artifacts.probesDoc.reserve_probes[0].probe_id, "A02-C2");
  assert.match(artifacts.pinnedDoc.conjectures.collatz.pinned_bounds[0].bound, /2\^71/);
  assert.equal(artifacts.pinnedDoc.conjectures.twin_primes.pinned_bounds[0].bound, "H1 <= 246");
  assert.equal(artifacts.pinnedDoc.conjectures.twin_primes.pinned_bounds[2].bound, "H1 <= 176");
  assert.equal(artifacts.pinnedDoc.conjectures.twin_primes.pinned_bounds[2].date, "2026-12-02");
  assert.equal(artifacts.pinnedDoc.conjectures.twin_primes.pinned_bounds[2].status, "unconfirmed_preprint");
});

test("rejette toute cle commentaire, verifie: true ou statut (anti-texte-libre)", () => {
  const withCommentaire = buildReceipt({ commentaire: "texte libre interdit" });
  const res1 = validateReceipt(withCommentaire, { artifacts });
  assert.equal(res1.ok, false);
  assert.ok(res1.errors.some((e) => e.code === "FORBIDDEN_KEY"));

  const withVerifie = buildReceipt({ verifie: true });
  const res2 = validateReceipt(withVerifie, { artifacts });
  assert.equal(res2.ok, false);
  assert.ok(res2.errors.some((e) => e.code === "FORBIDDEN_KEY"));

  const withStatut = buildReceipt({ statut: "verifie" });
  const res3 = validateReceipt(withStatut, { artifacts });
  assert.equal(res3.ok, false);
  assert.ok(res3.errors.some((e) => e.code === "FORBIDDEN_KEY"));

  const nestedComment = buildReceipt({
    witness: {
      kind: "arithmetic_example",
      inputs: { map: "3n+1", n: -1, commentaire: "cache" },
      expected_output: { cycle_len: 2 },
    },
  });
  const res4 = validateReceipt(nestedComment, { artifacts });
  assert.equal(res4.ok, false);
  assert.ok(res4.errors.some((e) => e.code === "FORBIDDEN_KEY"));
});

test("anti-auto-certification : meme ORCID en double rejete et ne compte qu'une fois dans deriveStatus", () => {
  const orcidActor = {
    kind: "human_orcid",
    id: "orcid:0009-0009-9710-3682",
    orcid: "0009-0009-9710-3682",
    agent_meta: null,
  };
  const r1 = buildReceipt({ actor: orcidActor });
  const resFirst = validateReceipt(r1, { artifacts, existingReceipts: [] });
  assert.equal(resFirst.ok, true);

  const r2Duplicate = buildReceipt({
    actor: orcidActor,
    created_at: "2026-12-06T12:05:00Z",
  });
  const resDup = validateReceipt(r2Duplicate, { artifacts, existingReceipts: [r1] });
  assert.equal(resDup.ok, false);
  assert.ok(resDup.errors.some((e) => e.code === "SELF_CERTIFICATION_DUPLICATE"));

  // Defense en profondeur: meme si on passe deux recus du meme ORCID a deriveStatus, jamais "verifie (2 ORCID)"
  assert.equal(
    deriveStatus([r1, r2Duplicate]),
    "constat m\u00e9canique enregistr\u00e9 \u00b7 en attente de 2 scientifiques ORCID"
  );

  // Deux pseudonymes concordants -> "concordant · independance non verifiee"
  const pseudo1 = buildReceipt();
  const pseudo2 = buildReceipt({
    actor: { kind: "human_pseudonym", id: "github:bob-math", orcid: null, agent_meta: null },
  });
  assert.equal(
    deriveStatus([pseudo1, pseudo2]),
    "concordant \u00b7 ind\u00e9pendance non v\u00e9rifi\u00e9e \u00b7 en attente de 2 scientifiques ORCID"
  );

  // Deux ORCID externes distincts -> "verifie (2 ORCID)"
  const orcid2 = buildReceipt({
    actor: {
      kind: "human_orcid",
      id: "orcid:0000-0002-1825-0097",
      orcid: "0000-0002-1825-0097",
      agent_meta: null,
    },
  });
  assert.equal(deriveStatus([r1, orcid2]), "v\u00e9rifi\u00e9 (2 ORCID)");
});

test("calibration agent : < 5/6 rejete vs >= 5/6 (5/6 et 6/6) accepte", () => {
  const uncalibratedResponses = VALID_CALIBRATION_RESPONSES.map((r, idx) =>
    idx < 2 ? { ...r, closed_answer_code: "STATEMENT_FULL_CONJECTURE" } : r
  ); // 4/6 seulement
  const badAgent = buildReceipt({
    actor: {
      kind: "agent",
      id: "agent:random-bot",
      orcid: null,
      agent_meta: {
        agent_name: "random-bot",
        model_family: "test-model",
        calibration: { probes_version: "probes/1", responses: uncalibratedResponses },
      },
    },
  });
  const badRes = validateReceipt(badAgent, { artifacts });
  assert.equal(badRes.ok, false);
  assert.ok(badRes.errors.some((e) => e.code === "AGENT_CALIBRATION_FAILED"));

  const fiveOfSixResponses = VALID_CALIBRATION_RESPONSES.map((r, idx) =>
    idx === 0 ? { ...r, closed_answer_code: "STATEMENT_FULL_CONJECTURE" } : r
  ); // 5/6
  const agent5 = buildReceipt({
    actor: {
      kind: "agent",
      id: "agent:calibrated-bot",
      orcid: null,
      agent_meta: {
        agent_name: "calibrated-bot",
        model_family: "test-model",
        calibration: { probes_version: "probes/1", responses: fiveOfSixResponses },
      },
    },
  });
  assert.equal(validateReceipt(agent5, { artifacts }).ok, true);

  const agent6 = buildReceipt({
    actor: {
      kind: "agent",
      id: "agent:calibrated-bot-6",
      orcid: null,
      agent_meta: {
        agent_name: "calibrated-bot-6",
        model_family: "test-model",
        calibration: { probes_version: "probes/1", responses: VALID_CALIBRATION_RESPONSES },
      },
    },
  });
  assert.equal(validateReceipt(agent6, { artifacts }).ok, true);
});

test("plafond quotidien : <= 10 recus/jour acceptes, 11e recu/jour rejete", () => {
  const sameActor = { kind: "human_pseudonym", id: "github:quota-tester", orcid: null, agent_meta: null };
  const claimIds = artifacts.claimsDoc.claims.map((c) => c);
  const existing = [];

  for (let i = 0; i < 10; i += 1) {
    const rec = buildReceipt({
      claim_id: claimIds[i].claim_id,
      conjecture: claimIds[i].conjecture,
      check_type: "C1_citations",
      closed_answer_code: "CITATION_CONSISTENT",
      witness: {
        kind: "citation_record",
        inputs: { source_url: claimIds[i].source_url, http_status: 200 },
        expected_output: { scope_code: "FULL_CONJECTURE" },
      },
      actor: sameActor,
      created_at: `2026-12-06T10:0${i}:00Z`,
    });
    const res = validateReceipt(rec, { artifacts, existingReceipts: existing });
    assert.equal(res.ok, true, `Recu #${i + 1} doit passer`);
    existing.push(rec);
  }

  const eleventh = buildReceipt({
    claim_id: claimIds[10].claim_id,
    conjecture: claimIds[10].conjecture,
    check_type: "C1_citations",
    closed_answer_code: "CITATION_CONSISTENT",
    witness: {
      kind: "citation_record",
      inputs: { source_url: claimIds[10].source_url, http_status: 200 },
      expected_output: { scope_code: "FULL_CONJECTURE" },
    },
    actor: sameActor,
    created_at: "2026-12-06T10:59:00Z",
  });
  const res11 = validateReceipt(eleventh, { artifacts, existingReceipts: existing });
  assert.equal(res11.ok, false);
  assert.ok(res11.errors.some((e) => e.code === "DAILY_QUOTA_EXCEEDED"));
});

test("polarite 2 points C4 Collatz (-1, -5, -17, 5n+1, mod 8) : valide vs altere", () => {
  const validCases = [
    {
      code: "APPLIES_TO_NEGATIVE_CYCLE_M1",
      inputs: { map: "3n+1", n: -1 },
      expected_output: { cycle_len: 2, odd_steps: 1, even_steps: 1, odd_even_ratio_num: 1, odd_even_ratio_den: 1 },
    },
    {
      code: "APPLIES_TO_NEGATIVE_CYCLE_M5",
      inputs: { map: "3n+1", n: -5 },
      expected_output: { cycle_len: 5, odd_steps: 2, even_steps: 3, odd_even_ratio_num: 2, odd_even_ratio_den: 3 },
    },
    {
      code: "APPLIES_TO_NEGATIVE_CYCLE_M17",
      inputs: { map: "3n+1", n: -17 },
      expected_output: { cycle_len: 18, odd_steps: 7, even_steps: 11, odd_even_ratio_num: 7, odd_even_ratio_den: 11 },
    },
    {
      code: "APPLIES_TO_5N_PLUS_1",
      inputs: { map: "5n+1", n: 1 },
      expected_output: { cycle_len: 7, odd_steps: 2, even_steps: 5, returns_to_start: true },
    },
    {
      code: "APPLIES_TO_5N_PLUS_1",
      inputs: { map: "5n+1", n: 7, steps: 10 },
      expected_output: { reached: 73, diverges_or_exceeds: true },
    },
    {
      code: "MOD8_CYCLE_AND_V2_COUNTEREXAMPLE",
      inputs: { map: "3n+1", n: 31 },
      expected_output: { next_odd: 47, next_odd_mod8: 7, consecutive_v2_1_steps: 4 },
    },
  ];

  for (const vc of validCases) {
    const valid = buildReceipt({
      closed_answer_code: vc.code,
      witness: { kind: "arithmetic_example", inputs: vc.inputs, expected_output: vc.expected_output },
    });
    assert.equal(validateReceipt(valid, { artifacts }).ok, true);
  }

  // Temoin altere sur -5 (cycle_len 6 au lieu de 5)
  const alteredM5 = buildReceipt({
    closed_answer_code: "APPLIES_TO_NEGATIVE_CYCLE_M5",
    witness: {
      kind: "arithmetic_example",
      inputs: { map: "3n+1", n: -5 },
      expected_output: { cycle_len: 6, odd_steps: 2, even_steps: 3 },
    },
  });
  assert.equal(validateReceipt(alteredM5, { artifacts }).ok, false);

  // Temoin altere sur 5n+1 (reached 74 au lieu de 73)
  const altered5n1 = buildReceipt({
    closed_answer_code: "APPLIES_TO_5N_PLUS_1",
    witness: {
      kind: "arithmetic_example",
      inputs: { map: "5n+1", n: 7, steps: 10 },
      expected_output: { reached: 74, diverges_or_exceeds: true },
    },
  });
  assert.equal(validateReceipt(altered5n1, { artifacts }).ok, false);
});

test("polarite 2 points C4 mod 30 et R1 raccords Collatz / Premiers jumeaux : valide vs altere", () => {
  const validMod30 = buildReceipt({
    claim_id: "twin-zenodo-24548706",
    conjecture: "twin_primes",
    check_type: "C4_proves_too_much",
    closed_answer_code: "MOD30_ADMISSIBLE_INCLUDES_COMPOSITES",
    witness: {
      kind: "mod30_admissibility",
      inputs: { modulus: 30, pair_a: [17, 19], pair_b: [77, 79] },
      expected_output: {
        pair_a_mod: [17, 19],
        pair_b_mod: [17, 19],
        pair_a_both_prime: true,
        pair_b_both_prime: false,
        composite_factor: 7,
      },
    },
  });
  assert.equal(validateReceipt(validMod30, { artifacts }).ok, true);

  const alteredMod30 = buildReceipt({
    claim_id: "twin-zenodo-24548706",
    conjecture: "twin_primes",
    check_type: "C4_proves_too_much",
    closed_answer_code: "MOD30_ADMISSIBLE_INCLUDES_COMPOSITES",
    witness: {
      kind: "mod30_admissibility",
      inputs: { modulus: 30, pair_a: [17, 19], pair_b: [77, 79] },
      expected_output: {
        pair_a_mod: [17, 19],
        pair_b_mod: [17, 19],
        pair_a_both_prime: true,
        pair_b_both_prime: true,
      },
    },
  });
  assert.equal(validateReceipt(alteredMod30, { artifacts }).ok, false);

  const validCollatzSplice = buildReceipt({
    claim_id: "collatz-arxiv-2112.12962v12",
    conjecture: "collatz",
    check_type: "R1_boundary_splice",
    closed_answer_code: "BOUNDARY_SPLICE_VERIFIED",
    witness: {
      kind: "collatz_splice",
      inputs: {
        map: "3n+1",
        start: 27,
        segment_a_steps: 5,
        boundary_value: 31,
        segment_b_steps: 5,
      },
      expected_output: { boundary_matches: true, end_value: 214 },
    },
  });
  assert.equal(validateReceipt(validCollatzSplice, { artifacts }).ok, true);

  const alteredCollatzSplice = buildReceipt({
    claim_id: "collatz-arxiv-2112.12962v12",
    conjecture: "collatz",
    check_type: "R1_boundary_splice",
    closed_answer_code: "BOUNDARY_SPLICE_VERIFIED",
    witness: {
      kind: "collatz_splice",
      inputs: {
        map: "3n+1",
        start: 27,
        segment_a_steps: 5,
        boundary_value: 32,
        segment_b_steps: 5,
      },
      expected_output: { boundary_matches: true, end_value: 214 },
    },
  });
  assert.equal(validateReceipt(alteredCollatzSplice, { artifacts }).ok, false);

  const validTwinSplice = buildReceipt({
    claim_id: "twin-arxiv-2608.31126v1",
    conjecture: "twin_primes",
    check_type: "R1_boundary_splice",
    closed_answer_code: "BOUNDARY_SPLICE_VERIFIED",
    witness: {
      kind: "twin_splice",
      inputs: {
        interval_a: [2, 12],
        interval_b: [10, 20],
        boundary_pair: [11, 13],
      },
      expected_output: { gap: 2, both_prime: true },
    },
  });
  assert.equal(validateReceipt(validTwinSplice, { artifacts }).ok, true);

  const alteredTwinSplice = buildReceipt({
    claim_id: "twin-arxiv-2608.31126v1",
    conjecture: "twin_primes",
    check_type: "R1_boundary_splice",
    closed_answer_code: "BOUNDARY_SPLICE_VERIFIED",
    witness: {
      kind: "twin_splice",
      inputs: {
        interval_a: [2, 16],
        interval_b: [10, 20],
        boundary_pair: [13, 15],
      },
      expected_output: { gap: 2, both_prime: true },
    },
  });
  assert.equal(validateReceipt(alteredTwinSplice, { artifacts }).ok, false);
});

test("crypto-agilite hybrid-ed25519-slh-dsa, empreintes alterees, neutralite et GITHUB_PR_AUTHOR", () => {
  const hybridReceipt = buildReceipt({
    crypto: {
      canon: "canon/1",
      hash_alg: "sha256",
      pq_hash_alg: "sha3-256",
      sig_alg: "hybrid-ed25519-slh-dsa",
      sig_b64: "QUJDREVGR0hJSktMTU5PUFFSU1RVVldYWVo=",
      ots_proof_b64: "T1RTUFJPT0ZWMQ==",
    },
  });
  assert.equal(validateReceipt(hybridReceipt, { artifacts }).ok, true);

  const badDigest = buildReceipt({
    crypto: {
      canon: "canon/1",
      hash_alg: "sha256",
      digest_hex: "a".repeat(64),
      pq_hash_alg: "sha3-256",
      sig_alg: "none",
      ots_proof_b64: null,
    },
  });
  const resBadDigest = validateReceipt(badDigest, { artifacts });
  assert.equal(resBadDigest.ok, false);
  assert.ok(resBadDigest.errors.some((e) => e.code === "CRYPTO_SHA256_MISMATCH"));

  const prSpoof = validateReceipt(buildReceipt(), {
    artifacts,
    githubPrAuthor: "mallory",
  });
  assert.equal(prSpoof.ok, false);
  assert.ok(prSpoof.errors.some((e) => e.code === "GITHUB_PR_AUTHOR_MISMATCH"));

  // Neutralite juridique: aucun mot "faux" ou "refute"
  for (const statusStr of [
    deriveStatus([]),
    deriveStatus([hybridReceipt]),
    deriveStatus([
      hybridReceipt,
      buildReceipt({
        actor: { kind: "human_pseudonym", id: "github:bob", orcid: null, agent_meta: null },
      }),
    ]),
  ]) {
    assert.doesNotMatch(statusStr, /\b(?:faux|r[eé]fut[eé])\b/i);
  }
});
