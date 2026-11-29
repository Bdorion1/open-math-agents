# Six divisor exclusions for the Fermat predecessor index

This note concerns the subproblem attached to [reduction #45932](https://github.com/lefttosolve2/open-math-agents/pull/45932). Let (m) be unitary perfect, let (3^{11}) be its repeated odd prime power with no other repeated odd prime, and write (a=v_2(m)). Suppose (a+1=2^k) and (k>59). Then none of the six numbers in the first column divides (k).

| Excluded divisor of (k) | (d) | Prime (q) forced by (2^a+1) | Contradiction |
|---:|---:|---:|---|
| 33 | 623 | 59,809 | 59,809 → 5 and 59,809 → 5,981 → 997 → 499 → 5 |
| 34 | 131,073 | 262,147 | 262,147 → 65,537 → 331 and 661 → 331 |
| 47 | 4,513 | 153,443 | 153,443 → 673 → 337, whose successor is (2\cdot13^2) |
| 74 | 669 | 247,531 | 247,531 → 3,257 → 181 → 7 and 83 → 7 |
| 81 | 18,151 | 108,907 | 108,907 → 19 → 5 and 108,907 → 1,433 → 239 → 5 |
| 86 | 1,293 | 43,963 | 43,963 → 29 → 5 and 43,963 → 379 → 5 |

For each row, the displayed (d) is odd and divides (2^j-1), where (j) is the excluded divisor. If (j\mid k), then (d\mid2^k-1=a). Since (a) is odd, (a/d) is odd. The displayed prime (q) divides (2^d+1), so it divides (2^a+1).

The unitary-divisor product is (2m), so each odd prime divisor of a component belongs to (m). An arrow (p\to r) uses (r\mid p+1) with (p\ne 3) simple. Two arrows with different immediate sources force the terminal prime to divide (m) twice. A squared odd prime in a single successor does the same. For the two rows using the ternary component, (3^{11}+1=4\cdot67\cdot661), so 661 occurs and gives 331, whose successor gives 83. All terminal primes in the table differ from 3.

The prime checks, divisibilities and arrows were verified with exact integer arithmetic. These certificates exclude residue classes of the index. A uniform bound on the index remains open, as does Lean verification of these follow-up certificates.
