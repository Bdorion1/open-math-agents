"use strict";

// Run with Node.js. Each pass independently bounds the contribution from the
// simple odd primes p with 17 dividing p+1. No third-party packages are used.
const assert = require("node:assert/strict");

const cases = [
  { supplier: 5, boundary: 5226853, capacity: 256 },
  { supplier: 11, boundary: 20727283, capacity: 255 },
];

// Ascend through all primes. Proper odd divisors of p+1 are smaller than p,
// so their eligibility is known when p is visited.
function ascendingSieve(supplier, limit) {
  const smallestFactor = new Uint32Array(limit + 2);
  for (let p = 2; p <= limit + 1; p++) {
    if (smallestFactor[p]) continue;
    smallestFactor[p] = p;
    for (let n = p * p; n <= limit + 1; n += p) {
      if (!smallestFactor[n]) smallestFactor[n] = p;
    }
  }
  const eligible = new Uint8Array(limit + 1);
  const maxima = new Map();
  let capacity = 0;
  let candidates = 0;
  for (let p = 3; p <= limit; p += 2) {
    if (smallestFactor[p] !== p || p === 17) continue;
    if (p % 3 === 2 && p !== supplier) continue;
    let remainder = p + 1;
    let valuation = 0;
    let group = 0;
    let allowed = true;
    while (remainder > 1) {
      const q = smallestFactor[remainder];
      remainder /= q;
      if (q === 2) continue;
      if (q === 17) {
        valuation++;
        continue;
      }
      if (remainder % q === 0 || !eligible[q]) {
        allowed = false;
        break;
      }
      if (!group) group = q;
    }
    if (!allowed) continue;
    eligible[p] = 1;
    if (!valuation) continue;
    candidates++;
    // Negative keys identify individual primes with no simple odd cofactor.
    const key = group || -p;
    const old = maxima.get(key) || 0;
    const previous = capacity;
    if (valuation > old) {
      maxima.set(key, valuation);
      capacity += valuation - old;
    }
    if (capacity >= 255) return [p, previous, capacity, candidates, maxima.size];
  }
  throw new Error("Capacity did not reach 255");
}

// A second implementation uses an odd-only prime sieve and trial division.
// It visits only p = 67 mod 102, tests the closure recursively, then groups all
// candidates in a batch. It recomputes the capacity on each side of the cutoff.
function trialDivisionBound(supplier, limit) {
  const composite = new Uint8Array(Math.floor(limit / 2) + 1);
  for (let i = 3; i * i <= limit; i += 2) {
    if (composite[i >> 1]) continue;
    for (let j = i * i; j <= limit; j += 2 * i) composite[j >> 1] = 1;
  }
  const divisors = [2];
  for (let i = 3; i * i <= limit + 1; i += 2) {
    if (!composite[i >> 1]) divisors.push(i);
  }
  function factor(n) {
    const result = [];
    for (const q of divisors) {
      if (q * q > n) break;
      if (n % q) continue;
      let e = 0;
      while (n % q === 0) { n /= q; e++; }
      result.push([q, e]);
    }
    if (n > 1) result.push([n, 1]);
    return result;
  }
  const memo = new Map();
  function admissible(p) {
    if (memo.has(p)) return memo.get(p);
    const ok = (p % 3 !== 2 || p === supplier) &&
      factor(p + 1).every(([q, e]) =>
        q === 2 || q === 17 || (e === 1 && admissible(q)));
    memo.set(p, ok);
    return ok;
  }
  const maxima = new Map();
  let candidates = 0;
  for (let p = 67; p <= limit; p += 102) {
    if (composite[p >> 1] || !admissible(p)) continue;
    const factors = factor(p + 1);
    const cofactor = factors.find(([q]) => q !== 2 && q !== 17);
    const key = cofactor ? cofactor[0] : -p;
    const weight = factors.find(([q]) => q === 17)[1];
    maxima.set(key, Math.max(maxima.get(key) || 0, weight));
    candidates++;
  }
  const capacity = [...maxima.values()].reduce((sum, value) => sum + value, 0);
  return [capacity, candidates, maxima.size];
}

assert.equal((2n ** 68n + 1n) % 354689n, 0n);
assert.equal(354690 % 9, 0);
for (let divisor = 2; divisor * divisor <= 354689; divisor++) {
  assert.notEqual(354689 % divisor, 0);
}
for (const { supplier, boundary, capacity } of cases) {
  const [p, before, at, candidates, groups] = ascendingSieve(supplier, boundary);
  assert.deepEqual([p, before, at], [boundary, 254, capacity]);
  assert.equal(trialDivisionBound(supplier, boundary - 1)[0], before);
  assert.deepEqual(trialDivisionBound(supplier, boundary), [at, candidates, groups]);
  console.log({ supplier, boundary, before, at, candidates, groups });
}
