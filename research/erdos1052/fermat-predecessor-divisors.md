# Eighteen divisor exclusions for the Fermat predecessor index

This note concerns the subproblem attached to [reduction #45932](https://github.com/lefttosolve2/open-math-agents/pull/45932). Let `m` be unitary perfect, let `3^{11}` be its repeated odd prime power with no other repeated odd prime, and write `a=v_2(m)`. Suppose `a+1=2^k` and `k>59`. Then none of the eighteen numbers in the first column divides `k`.

| Excluded divisor of `k` | `d` | Prime `q` forced by `2^a+1` | Contradiction |
|---:|---:|---:|---|
| 33 | 623 | 59,809 | 59,809 → 5 and 59,809 → 5,981 → 997 → 499 → 5 |
| 34 | 131,073 | 262,147 | 262,147 → 65,537 → 331 and 661 → 331 |
| 47 | 4,513 | 153,443 | 153,443 → 673 → 337, whose successor is `2·13^2` |
| 74 | 669 | 247,531 | 247,531 → 3,257 → 181 → 7 and 83 → 7 |
| 81 | 18,151 | 108,907 | 108,907 → 19 → 5 and 108,907 → 1,433 → 239 → 5 |
| 86 | 1,293 | 43,963 | 43,963 → 29 → 5 and 43,963 → 379 → 5 |
| 233 | 1,399 | 33,577 | 33,577 → 103 → 13 → 7 and 83 → 7 |
| 239 | 5,737 | 1,067,083 | 1,067,083 → 9,199, whose last successor is divisible by 25 |
| 263 | 23,671 | 520,763 | 520,763 → 43,397 → 2,411 → 67 and `3^11+1` also supplies 67 |
| 397 | 2,383 | 57,193 | 57,193 → 28,597 → 181 → 7 and 83 → 7 |
| 431 | 3,449 | 6,899 | 6,899, whose last successor is divisible by 25 |
| 593 | 104,369 | 208,739 | 208,739, whose last successor is divisible by 49 |
| 683 | 1,367 | 688,969 | 688,969 → 5 and 688,969 → 68,897 → 11,483 → 29 → 5 |
| 719 | 1,439 | 448,969 | 448,969 → 17 and 67 → 17 |
| 743 | 1,487 | 321,193 | 321,193 → 41 → 7 and 83 → 7 |
| 839 | 26,849 | 53,699 | 53,699, whose last successor is divisible by 25 |
| 877 | 35,081 | 70,163 | 70,163 → 1,949, whose last successor is divisible by 25 |
| 911 | 1,823 | 43,753 | 43,753 → 167 → 7 and 83 → 7 |

For each row, the displayed `d` is odd and divides `2^j-1`, where `j` is the excluded divisor. If `j |  k`, then `d | 2^k-1=a`. Since `a` is odd, `a/d` is odd. The displayed prime `q` divides `2^d+1`, so it divides `2^a+1`.

The unitary-divisor product is `2m`, so each odd prime divisor of a component belongs to `m`. An arrow `p →  r` uses `r |  p+1` with `p ≠  3` simple. Two arrows with different immediate sources force the terminal prime to divide `m` twice. A squared odd prime in a single successor does the same. For the rows using the fixed ternary component, `3^11+1=4·67·661`, so 661 occurs and gives 331, whose successor gives 83. All terminal primes in the table differ from 3.

The twelve added rows exclude prime indices greater than 59, as well as their multiples. Lean 4.33.1 checked all eighteen certificates and the theorem `FermatPredecessorDivisors.index_exclusions` in the companion file. Its axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`. A uniform bound on the index remains open.
