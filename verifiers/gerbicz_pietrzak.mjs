/**
 * Gerbicz-Pietrzak Stage 2 proof verifier (browser + Node ESM, zero external dependencies).
 * Verifies y === (a^k)^(2^n) mod N via optional Gerbicz tail anchor + Pietrzak halving rounds.
 */

const TEXT_ENCODER = new TextEncoder();
const DOMAIN_PREFIX = 'discoveria.gerbicz-pietrzak.v1|';

const SHA256_K = new Uint32Array([
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]);

const SHA256_H0 = new Uint32Array([
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
]);

function rotr(x, n) {
  return (x >>> n) | (x << (32 - n));
}

/**
 * Pure-JS FIPS 180-4 SHA-256 returning a 32-byte Uint8Array (sync fallback when WebCrypto is absent).
 */
export function sha256Sync(bytes) {
  const src = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  const len = src.length;
  const bitLen = len * 8;
  const totalLen = Math.ceil((len + 9) / 64) * 64;
  const buf = new Uint8Array(totalLen);
  buf.set(src);
  buf[len] = 0x80;
  const view = new DataView(buf.buffer);
  view.setUint32(totalLen - 8, Math.floor(bitLen / 0x100000000), false);
  view.setUint32(totalLen - 4, bitLen >>> 0, false);

  const h = new Uint32Array(SHA256_H0);
  const w = new Uint32Array(64);

  for (let off = 0; off < totalLen; off += 64) {
    for (let i = 0; i < 16; i++) {
      w[i] = view.getUint32(off + i * 4, false);
    }
    for (let i = 16; i < 64; i++) {
      const s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >>> 3);
      const s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >>> 10);
      w[i] = (w[i - 16] + s0 + w[i - 7] + s1) >>> 0;
    }

    let [a, b, c, d, e, f, g, hh] = h;
    for (let i = 0; i < 64; i++) {
      const S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
      const ch = (e & f) ^ (~e & g);
      const temp1 = (hh + S1 + ch + SHA256_K[i] + w[i]) >>> 0;
      const S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
      const maj = (a & b) ^ (a & c) ^ (b & c);
      const temp2 = (S0 + maj) >>> 0;
      hh = g;
      g = f;
      f = e;
      e = (d + temp1) >>> 0;
      d = c;
      c = b;
      b = a;
      a = (temp1 + temp2) >>> 0;
    }

    h[0] = (h[0] + a) >>> 0;
    h[1] = (h[1] + b) >>> 0;
    h[2] = (h[2] + c) >>> 0;
    h[3] = (h[3] + d) >>> 0;
    h[4] = (h[4] + e) >>> 0;
    h[5] = (h[5] + f) >>> 0;
    h[6] = (h[6] + g) >>> 0;
    h[7] = (h[7] + hh) >>> 0;
  }

  const out = new Uint8Array(32);
  const outView = new DataView(out.buffer);
  for (let i = 0; i < 8; i++) {
    outView.setUint32(i * 4, h[i], false);
  }
  return out;
}

async function sha256Async(bytes) {
  const subtle = globalThis.crypto?.subtle;
  if (subtle && typeof subtle.digest === 'function') {
    const digestBuf = await subtle.digest('SHA-256', bytes);
    return new Uint8Array(digestBuf);
  }
  return sha256Sync(bytes);
}

function digestToChallenge(digest) {
  let r = 0n;
  for (let i = 0; i < 16; i++) {
    r = (r << 8n) | BigInt(digest[i]);
  }
  return r === 0n ? 1n : r;
}

function encodeChallengeInput(nHex, x, y, t, mu) {
  const msg = `${DOMAIN_PREFIX}${nHex}|${x.toString(16)}|${y.toString(16)}|${String(t)}|${mu.toString(16)}`;
  return TEXT_ENCODER.encode(msg);
}

/**
 * Deterministic 128-bit Fiat-Shamir challenge r_i in [1, 2^128 - 1] via WebCrypto SHA-256.
 */
export async function fiatShamirChallenge(nHex, x, y, t, mu) {
  const digest = await sha256Async(encodeChallengeInput(nHex, x, y, t, mu));
  return digestToChallenge(digest);
}

/**
 * Synchronous Fiat-Shamir challenge r_i in [1, 2^128 - 1] using pure-JS SHA-256.
 */
export function fiatShamirChallengeSync(nHex, x, y, t, mu) {
  const digest = sha256Sync(encodeChallengeInput(nHex, x, y, t, mu));
  return digestToChallenge(digest);
}

/**
 * Modular exponentiation (4-bit fixed window) using exact BigInt arithmetic.
 */
export function modPow(base, exp, mod) {
  if (typeof base !== 'bigint' || typeof exp !== 'bigint' || typeof mod !== 'bigint') {
    throw new TypeError('modPow arguments must be bigint');
  }
  if (mod <= 1n) {
    throw new RangeError('Modulus must be > 1n');
  }
  if (exp < 0n) {
    throw new RangeError('Exponent must be >= 0n');
  }
  if (exp === 0n) {
    return 1n;
  }

  let b = base % mod;
  if (b < 0n) b += mod;
  if (b === 0n) return 0n;

  const table = new Array(16);
  table[0] = 1n;
  table[1] = b;
  for (let i = 2; i < 16; i++) {
    table[i] = (table[i - 1] * b) % mod;
  }

  const hex = exp.toString(16);
  let res = 1n;
  for (let i = 0; i < hex.length; i++) {
    if (i > 0) {
      res = (res * res) % mod;
      res = (res * res) % mod;
      res = (res * res) % mod;
      res = (res * res) % mod;
    }
    const nibble = parseInt(hex[i], 16);
    if (nibble !== 0) {
      res = (res * table[nibble]) % mod;
    }
  }
  return res;
}

function repeatedSquare(x, steps, mod) {
  let cur = x % mod;
  for (let i = 0; i < steps; i++) {
    cur = (cur * cur) % mod;
  }
  return cur;
}

function parseNonNegBigInt(val) {
  if (typeof val === 'bigint') {
    return val >= 0n ? val : null;
  }
  if (typeof val === 'number') {
    return Number.isSafeInteger(val) && val >= 0 ? BigInt(val) : null;
  }
  if (typeof val === 'string') {
    if (/^(?:0x[0-9a-fA-F]+|\d+)$/.test(val)) {
      return BigInt(val);
    }
    return null;
  }
  return null;
}

function parseAndCheckPrefix(proof) {
  if (!proof || typeof proof !== 'object' || Array.isArray(proof)) {
    return { valid: false, reason: 'INVALID_PROOF_OBJECT' };
  }

  const N = parseNonNegBigInt(proof.N);
  if (N === null || N <= 3n) {
    return { valid: false, reason: 'INVALID_MODULUS' };
  }

  const a = parseNonNegBigInt(proof.a);
  if (a === null || a < 1n) {
    return { valid: false, reason: 'INVALID_BASE' };
  }

  const k = parseNonNegBigInt(proof.k);
  if (k === null || k < 0n) {
    return { valid: false, reason: 'INVALID_K' };
  }

  const n = proof.n;
  if (typeof n !== 'number' || !Number.isSafeInteger(n) || n < 1) {
    return { valid: false, reason: 'INVALID_EXPONENT_N' };
  }

  const x0 = parseNonNegBigInt(proof.x0);
  const y = parseNonNegBigInt(proof.y);
  if (x0 === null || y === null || x0 <= 0n || x0 >= N || y <= 0n || y >= N) {
    return { valid: false, reason: 'RESIDUE_OUT_OF_RANGE' };
  }

  if (!Array.isArray(proof.mus)) {
    return { valid: false, reason: 'INVALID_MUS_ARRAY' };
  }

  const mus = new Array(proof.mus.length);
  for (let i = 0; i < proof.mus.length; i++) {
    const mu = parseNonNegBigInt(proof.mus[i]);
    if (mu === null || mu <= 0n || mu >= N) {
      return { valid: false, reason: 'MU_OUT_OF_RANGE', round: i };
    }
    mus[i] = mu;
  }

  let hasTail = false;
  let tailAnchor = 0n;
  let tailSteps = 0;
  if (proof.tailAnchor !== undefined) {
    hasTail = true;
    const parsedTail = parseNonNegBigInt(proof.tailAnchor);
    if (parsedTail === null || parsedTail <= 0n || parsedTail >= N) {
      return { valid: false, reason: 'TAIL_ANCHOR_OUT_OF_RANGE' };
    }
    tailAnchor = parsedTail;
    if (
      typeof proof.tailSteps !== 'number' ||
      !Number.isSafeInteger(proof.tailSteps) ||
      proof.tailSteps < 0 ||
      proof.tailSteps > n
    ) {
      return { valid: false, reason: 'INVALID_TAIL_STEPS' };
    }
    tailSteps = proof.tailSteps;
  } else if (proof.tailSteps !== undefined) {
    return { valid: false, reason: 'TAIL_ANCHOR_MISSING' };
  }

  // 1. Verify initial base power x0 === a^k mod N
  if (modPow(a, k, N) !== x0) {
    return { valid: false, reason: 'INITIAL_BASE_MISMATCH' };
  }

  // 2. Verify optional Gerbicz tail checkpoint anchor
  if (hasTail && repeatedSquare(tailAnchor, tailSteps, N) !== y) {
    return { valid: false, reason: 'GERBICZ_TAIL_MISMATCH' };
  }

  return { valid: true, N, n, x0, y, mus };
}

function finalizePietrzak(round, musLength, xi, yi, N, modPowsDone) {
  if (round !== musLength) {
    return { valid: false, reason: 'PROOF_LENGTH_MISMATCH', round, expected: musLength };
  }
  if ((xi * xi) % N !== yi) {
    return { valid: false, reason: 'FINAL_SQUARING_MISMATCH' };
  }
  return {
    valid: true,
    reason: 'OK',
    rounds: round,
    modPowsDone,
  };
}

/**
 * Verifies a Gerbicz-Pietrzak proof asynchronously (uses WebCrypto SubtleCrypto SHA-256).
 * Accepts bigint or decimal/0x-hex string values for multi-precision integers.
 */
export async function verifyGerbiczPietrzakProof(proof) {
  const prep = parseAndCheckPrefix(proof);
  if (!prep.valid) return prep;

  const { N, n, x0, y, mus } = prep;
  const nHex = N.toString(16);
  let xi = x0;
  let yi = y;
  let ti = n;
  let round = 0;
  let modPowsDone = 1;

  while (ti > 1) {
    if (round >= mus.length) {
      return { valid: false, reason: 'PROOF_TOO_SHORT', round };
    }
    const mu = mus[round];
    let xBase = xi;
    let tWork = ti;
    if (tWork % 2 === 1) {
      xBase = (xBase * xBase) % N;
      tWork -= 1;
    }
    const h = tWork / 2;
    const r = await fiatShamirChallenge(nHex, xi, yi, ti, mu);
    xi = (modPow(xBase, r, N) * mu) % N;
    yi = (modPow(mu, r, N) * yi) % N;
    modPowsDone += 2;
    ti = h;
    round++;
  }

  return finalizePietrzak(round, mus.length, xi, yi, N, modPowsDone);
}

/**
 * Synchronous variant of verifyGerbiczPietrzakProof using pure-JS SHA-256.
 */
export function verifyGerbiczPietrzakProofSync(proof) {
  const prep = parseAndCheckPrefix(proof);
  if (!prep.valid) return prep;

  const { N, n, x0, y, mus } = prep;
  const nHex = N.toString(16);
  let xi = x0;
  let yi = y;
  let ti = n;
  let round = 0;
  let modPowsDone = 1;

  while (ti > 1) {
    if (round >= mus.length) {
      return { valid: false, reason: 'PROOF_TOO_SHORT', round };
    }
    const mu = mus[round];
    let xBase = xi;
    let tWork = ti;
    if (tWork % 2 === 1) {
      xBase = (xBase * xBase) % N;
      tWork -= 1;
    }
    const h = tWork / 2;
    const r = fiatShamirChallengeSync(nHex, xi, yi, ti, mu);
    xi = (modPow(xBase, r, N) * mu) % N;
    yi = (modPow(mu, r, N) * yi) % N;
    modPowsDone += 2;
    ti = h;
    round++;
  }

  return finalizePietrzak(round, mus.length, xi, yi, N, modPowsDone);
}
