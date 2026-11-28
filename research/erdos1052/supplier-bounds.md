# A large prime must supply the 17-part

Let n be unitary perfect with 17 as its only repeated odd prime. Write `a = v₂(n)`, `e = v₁₇(n)`, and let P contain its simple odd prime factors. Assume `a ≡ 4 (mod 8)` and `256 | e`. If 5 or 11 divides n, some p in P with `17 | p+1` is at least **5,226,853** or **80,317,723**, respectively. The middle row records the intermediate bound before using the analytic step.

| Divisor of n | Lower bound on p | Capacity below the bound | Capacity including the bound |
|---:|---:|---:|---:|
| 5 | 5,226,853 | 254 | 256 |
| 11, using only prime-factor closure | 20,727,283 | 254 | 255 |
| 11, using the forced divisor 13 | **80,317,723** | 254 | 255 |

This is a necessary condition. The first prime reaching the capacity threshold need not occur in any solution. The upper bound on a sought in [#46430](https://github.com/lefttosolve2/open-math-agents/pull/46430) remains open in both rows.

## Why the successors must supply at least 255 factors of 17

The unitary-divisor identity equates `(2^a+1)(1+17^e) ∏(p+1)` and `2^(a+1) 17^e ∏p`, with all products over P. Its prime-factor consequences are the closure, uniqueness, and square exclusions from the project's `facts` lemma. Every odd prime q other than 17 dividing a left-hand factor belongs to P. Its exponent on the right is one, so it divides at most one such factor, and its square divides none.

Write a = 4m, where m is odd. If 17 divided m, then a would be an odd multiple of 68. The prime 354689 divides `2^68+1` and hence `2^a+1`. It would belong to P, although its successor 354690 is divisible by 9. Thus 17 does not divide m. The binomial expansion of `16^m = (17−1)^m` gives `2^a+1 ≡ 17m (mod 289)`. Exactly one factor of 17 comes from this term. Since 17 does not divide `1+17^e`, it follows that

```
sum over p in P of v₁₇(p+1) = e−1 ≥ 255.
```

## Bounding this sum below a proposed cutoff

Choose s equal to 5 or 11 according to the row. Its successor is divisible by 3, so every p in P congruent to 2 modulo 3 equals s. In particular 5 and 11 cannot both divide n.

1. Visit odd primes in increasing order, omitting 17 and every prime congruent to 2 modulo 3 other than s. Retain p only if each odd prime q other than 17 dividing p+1 occurs just once and has already been retained. These q are smaller than p. Induction shows every p in P passes. The test can admit other primes.
2. Among the retained p with `17 | p+1`, group p by the least odd prime q other than 17 dividing p+1. If no such q exists, give p its own group. At most one actual supplier occurs in each group because q occurs only once in the balance identity.
3. Sum the largest `v₁₇(p+1)` in each group. This bounds the contribution of all actual suppliers up to the cutoff. Below each displayed prime that sum is only 254, proving that some supplier must meet or exceed the bound.

Run `node research/erdos1052/supplier-bounds.js` to reproduce the table. One implementation uses a smallest-prime-factor sieve with forward induction. The other uses ordinary trial division with recursive tests and independently groups candidate primes on both sides of the cutoff. It suffices in the second implementation to test p congruent to 67 modulo 102. Indeed p is odd, p is −1 modulo 17, and p is 1 modulo 3 since neither exceptional supplier has successor divisible by 17. At the boundary the first row has 886 candidate primes in 196 groups, and the second has 826 in 192 groups.

## Why 11 forces 13 and sharpens the bound

Suppose s = 11. If a < 11, its residue forces a = 4. The successors of 11 and 3 already supply four factors of 2, exactly the entire two-part needed from the simple-prime successors in the balance. All successors are even, so P would be exactly {3,11}. Their successors supply no factor of 17, contradicting the required e−1. Hence a ≥ 11.

Suppose now that 13 is absent. In the parent reduction's path estimate, 11 is the only prime whose successor is divisible by 3. A prime whose successor is divisible by 11 is at least 43. A prime assigned to 7 is at least 181 once 13 is excluded, by the parent's `nx7` lemma. The corresponding weights for 3 and 7 are at most `(4/3)(12/11)(44/42)` and `(8/7)(182/180)`. The weights for 31 and 61 and the bound for leaves whose successor is divisible by 17 are as in [the repeated-17 reduction](https://github.com/lefttosolve2/open-math-agents/pull/46430). The leaf and path theorems then give the following upper bound on abundance.

```
(2049/2048)(83522/83521)(4/3)(12/11)(44/42)(8/7)(182/180)
  × (32/31)(62/61)(488/486)(128/126)(2048/2047)(289/286)(68/66)(136/134)
= 478532555767808 / 240080367518145 < 2.
```

Unitary perfection gives abundance exactly 2. Thus 13 belongs to P, and its successor 14 consumes the only factor of 7. Repeat both capacity computations with the extra rule that any prime other than 13 with successor divisible by 7 is ineligible. The first prime where the upper bound reaches 255 is 80,317,723. The enumeration at that boundary contains 720 candidates in 185 groups.

`SeedAndSuccessors.lean` and `ElevenForcesThirteen.lean` contain drafts of the two symbolic arguments. The script checks the finite bounds independently of Lean. A project checker verdict for either of these research files is outstanding.

## Other divisors excluded from a

Each row below rules out an odd prime divisor d of a, solely from `a ≡ 4 (mod 8)` and the balance identity. If d divided a, a would be an odd multiple of 4d. Each chain starts with a prime divisor of `2^(4d)+1`. Each arrow leads to a prime dividing the preceding prime's successor. A squared terminal prime violates squarefreeness. Two chains ending in the same prime through different immediate predecessors violate uniqueness. These certificates do not depend on the 5/11 split.

| d | Contradiction certificate |
|---:|---|
| 3 | 241 → 11² |
| 5 | 61681 → 30841 → 2203 → 19 → 5<br>61681 → 30841 → 2203 → 29 → 5 |
| 11 | 353 → 3<br>353 → 59 → 3 |
| 13 | 858001 → 337 → 13² |
| 17 | 354689 → 3² |
| 19 | 1217 → 3<br>148961 → 3 |
| 29 | 59393 → 521 → 3² |
| 31 | 290657 → 251 → 3² |
| 41 | 13121 → 3² |
| 59 | 1889 → 3² |
| 61 | 977 → 3<br>977 → 163 → 41 → 3 |
| 67 | 75041 → 3² |
| 71 | 2273 → 3<br>1433633 → 3 |
| 79 | 994769 → 3² |
| 83 | 11953 → 43 → 11 → 3<br>11953 → 139 → 5 → 3 |
| 103 | 454849 → 5² |
| 109 | 598193 → 3² |
| 113 | 9041 → 3<br>9041 → 11 → 3 |
| 139 | 6673 → 71 → 3² |
| 157 | 7537 → 3769 → 5 → 3<br>7537 → 3769 → 29 → 3 |
| 163 | 2609 → 3² |
| 179 | 94513 → 43 → 11 → 3<br>94513 → 157 → 79 → 5 → 3 |
| 181 | 2897 → 3² |
| 197 | 72497 → 3<br>72497 → 281 → 3 |

The row for 3 is included for comparison with #46430. These 24 certificates make no assertion about prime divisors outside the table.
