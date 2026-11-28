// Finite experiments for Erdos396.erdos_396.R2.H2. Run with Node.js.
// For p > 2k and p | x = n-i, the units digit i is carry-free.
// All higher digits of n are precisely those of x/p. Kummer's theorem
// therefore makes a no-carry test on x/p exact for this prime.
// Store the largest failing p for each x. A sliding maximum then gives
// the exact critical cutoff for each endpoint, for every B >= 2k.
'use strict';

function obstructionTable(limit, k) {
  const composite = new Uint8Array(limit + 1);
  const largest = new Uint32Array(limit + 1);
  for (let p = 2; p <= limit; ++p) {
    if (composite[p]) continue;
    for (let j = p * p; j <= limit; j += p) composite[j] = 1;
    if (p <= 2 * k) continue;
    for (let q = 1, x = p; x <= limit; ++q, x += p) {
      let digits = q;
      while (digits > 0 && 2 * (digits % p) < p) {
        digits = Math.floor(digits / p);
      }
      if (digits === 0) largest[x] = p;
    }
  }
  return largest;
}

function primeFactors(n) {
  const result = [];
  for (let d = 2; d * d <= n; ++d) {
    if (n % d) continue;
    result.push(d);
    do n /= d; while (n % d === 0);
  }
  if (n > 1) result.push(n);
  return result;
}

// Independent trial factorization and Legendre's formula at the actual
// endpoint. Checks the largest failing prime, including for repeated powers.
function legendreObstruction(n, k) {
  let worst = 0;
  for (let i = 0; i <= k; ++i) {
    for (const p of primeFactors(n - i)) {
      if (p <= 2 * k) continue;
      let valuation = 0;
      for (let power = p; power <= 2 * n; power *= p) {
        valuation += Math.floor(2 * n / power) - 2 * Math.floor(n / power);
      }
      if (valuation === 0) worst = Math.max(worst, p);
    }
  }
  return worst;
}

function countAtMost(sorted, cutoff) {
  let lo = 0, hi = sorted.length;
  while (lo < hi) {
    const mid = Math.floor((lo + hi) / 2);
    if (sorted[mid] <= cutoff) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}

function measure(k, minM, maxM, T, comparison) {
  const largest = obstructionTable(maxM * T - 1, k);
  const rows = [];
  for (let M = minM; M <= maxM; ++M) {
    const scores = new Uint32Array(T);
    for (let t = 0; t < T; ++t) {
      const n = M * (t + 1) - 1;
      let score = 0;
      for (let i = 0; i <= k; ++i) score = Math.max(score, largest[n - i]);
      scores[t] = score;
    }
    for (let j = 0; j < 96; ++j) {
      const t = j < 32 ? j : (j * 7919 + 13 * M) % T;
      const n = M * (t + 1) - 1;
      if (scores[t] !== legendreObstruction(n, k)) throw Error('Legendre mismatch');
    }
    scores.sort();
    const sqrt = Math.floor(Math.sqrt(M * T));
    if (!(sqrt * sqrt <= M * T && M * T < (sqrt + 1) ** 2)) throw Error('sqrt');
    const budget = B => (k + 1) * (Math.floor(T / B) + sqrt + 1);
    const passes = B => countAtMost(scores, B) > budget(B);
    let lo = Math.max(2, 2 * k, ...primeFactors(M)), hi = M * T;
    if (!passes(hi)) throw Error('No feasible B for this T');
    while (lo < hi) {
      const mid = Math.floor((lo + hi) / 2);
      if (passes(mid)) hi = mid;
      else lo = mid + 1;
    }
    rows.push({M, minB: lo, goodBefore: countAtMost(scores, lo - 1),
      budgetBefore: budget(lo - 1), goodAt: countAtMost(scores, lo),
      budgetAt: budget(lo), goodComparison: countAtMost(scores, comparison),
      budgetComparison: budget(comparison)});
  }
  return rows;
}

// Independent enumeration by the original progression. For a failing prime
// above the tested cutoff, solve p*q+i+1 = M*(t+1) for q mod M. At each
// matching endpoint evaluate Legendre's floors at n rather than using digits.
function directCounts(k, M, T, cutoffs) {
  const limit = M * T - 1;
  const composite = new Uint8Array(limit + 1);
  const worst = new Uint32Array(T);
  const lower = Math.min(...cutoffs);
  if (lower <= M) throw Error('Direct verifier assumes all tested primes exceed M');
  const inverse = new Uint32Array(M);
  for (let a = 1; a < M; ++a) {
    for (let inv = 1; inv < M; ++inv) {
      if ((a * inv) % M === 1) { inverse[a] = inv; break; }
    }
  }
  for (let p = 2; p <= limit; ++p) {
    if (composite[p]) continue;
    for (let c = p * p; c <= limit; c += p) composite[c] = 1;
    if (p <= lower) continue;
    const inv = inverse[p % M];
    for (let i = 0; i <= k; ++i) {
      const first = M - ((i + 1) * inv % M);
      for (let q = first; p * q + i <= limit; q += M) {
        const n = p * q + i;
        let valuation = 0;
        for (let power = p; power <= 2 * n; power *= p) {
          valuation += Math.floor(2 * n / power) - 2 * Math.floor(n / power);
        }
        if (valuation === 0) worst[(n + 1) / M - 1] = p;
      }
    }
  }
  return cutoffs.map(B => worst.reduce((count, p) => count + (p <= B), 0));
}

// Fixed finite experiment. This test leaves the unbounded-M and general-k
// quantifiers of the research question open.
const k = 3;
const T = 2 ** 20;
const rows = measure(k, 5, 16, T, 4096);
const common = Math.max(...rows.map(row => row.minB));
for (const row of rows) {
  const [before, at, shared] = directCounts(k, row.M, T, [row.minB - 1, row.minB, common]);
  if (before !== row.goodBefore || at !== row.goodAt ||
      before > row.budgetBefore || at <= row.budgetAt) throw Error('Boundary mismatch');
  row.goodCommon = shared;
  row.budgetCommon = (k + 1) * (Math.floor(T / common) + Math.floor(Math.sqrt(row.M * T)) + 1);
  if (shared <= row.budgetCommon) throw Error('Common cutoff failed');
}
console.log(JSON.stringify({k, T, common, rows}, null, 2));
