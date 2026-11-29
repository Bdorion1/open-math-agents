import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Divisor exclusions for the Fermat predecessor index in Erdős 1052.
The balance lemmas come from DPS0340's early reduction. The fixed ternary
support and the index parameter are those in Rexarrior's reduction #45932. -/
namespace FermatPredecessorDivisors

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)

lemma index_seed {a k j d q : ℕ} (shape : a + 1 = 2 ^ k) (odd : Odd a)
    (order : (2 : ℕ) ^ j ≡ 1 [MOD d]) (witness : q ∣ 2 ^ d + 1)
    (indexDivides : j ∣ k) : q ∣ 2 ^ a + 1 := by
  obtain ⟨t, rfl⟩ := indexDivides
  have h := order.pow t
  rw [one_pow, ← pow_mul, ← shape] at h
  have hd : d ∣ a := by
    simpa using (Nat.modEq_iff_dvd' (by omega : 1 ≤ a + 1)).mp h.symm
  obtain ⟨u, hau⟩ := hd
  obtain ⟨v, huv⟩ := (Nat.odd_mul.mp (hau ▸ odd)).2
  rw [hau, huv, pow_mul]
  have ho : Odd (2 * v + 1) := ⟨v, rfl⟩
  exact witness.trans (by simpa using ho.nat_add_dvd_pow_add_pow (2 ^ d) 1)

lemma cert_order_33 : (2 : ℕ) ^ 33 ≡ 1 [MOD 623] := by decide +kernel
lemma cert_divisor_33 : (59809 : ℕ) ∣ 2 ^ 623 + 1 := by decide +kernel

lemma cert_order_34 : (2 : ℕ) ^ 34 ≡ 1 [MOD 131073] := by decide +kernel
lemma cert_divisor_34 : (262147 : ℕ) ∣ 2 ^ 131073 + 1 := by decide +kernel

lemma cert_order_47 : (2 : ℕ) ^ 47 ≡ 1 [MOD 4513] := by decide +kernel
lemma cert_divisor_47 : (153443 : ℕ) ∣ 2 ^ 4513 + 1 := by decide +kernel

lemma cert_order_74 : (2 : ℕ) ^ 74 ≡ 1 [MOD 669] := by decide +kernel
lemma cert_divisor_74 : (247531 : ℕ) ∣ 2 ^ 669 + 1 := by decide +kernel

lemma cert_order_81 : (2 : ℕ) ^ 81 ≡ 1 [MOD 18151] := by decide +kernel
lemma cert_divisor_81 : (108907 : ℕ) ∣ 2 ^ 18151 + 1 := by decide +kernel

lemma cert_order_86 : (2 : ℕ) ^ 86 ≡ 1 [MOD 1293] := by decide +kernel
lemma cert_divisor_86 : (43963 : ℕ) ∣ 2 ^ 1293 + 1 := by decide +kernel

lemma cert_order_233 : (2 : ℕ) ^ 233 ≡ 1 [MOD 1399] := by decide +kernel
lemma cert_divisor_233 : (33577 : ℕ) ∣ 2 ^ 1399 + 1 := by decide +kernel

lemma cert_order_239 : (2 : ℕ) ^ 239 ≡ 1 [MOD 5737] := by decide +kernel
lemma cert_divisor_239 : (1067083 : ℕ) ∣ 2 ^ 5737 + 1 := by decide +kernel

lemma cert_order_263 : (2 : ℕ) ^ 263 ≡ 1 [MOD 23671] := by decide +kernel
lemma cert_divisor_263 : (520763 : ℕ) ∣ 2 ^ 23671 + 1 := by decide +kernel

lemma cert_order_397 : (2 : ℕ) ^ 397 ≡ 1 [MOD 2383] := by decide +kernel
lemma cert_divisor_397 : (57193 : ℕ) ∣ 2 ^ 2383 + 1 := by decide +kernel

lemma cert_order_431 : (2 : ℕ) ^ 431 ≡ 1 [MOD 3449] := by decide +kernel
lemma cert_divisor_431 : (6899 : ℕ) ∣ 2 ^ 3449 + 1 := by decide +kernel

lemma cert_order_593 : (2 : ℕ) ^ 593 ≡ 1 [MOD 104369] := by decide +kernel
lemma cert_divisor_593 : (208739 : ℕ) ∣ 2 ^ 104369 + 1 := by decide +kernel

lemma cert_order_683 : (2 : ℕ) ^ 683 ≡ 1 [MOD 1367] := by decide +kernel
lemma cert_divisor_683 : (688969 : ℕ) ∣ 2 ^ 1367 + 1 := by decide +kernel

lemma cert_order_719 : (2 : ℕ) ^ 719 ≡ 1 [MOD 1439] := by decide +kernel
lemma cert_divisor_719 : (448969 : ℕ) ∣ 2 ^ 1439 + 1 := by decide +kernel

lemma cert_order_743 : (2 : ℕ) ^ 743 ≡ 1 [MOD 1487] := by decide +kernel
lemma cert_divisor_743 : (321193 : ℕ) ∣ 2 ^ 1487 + 1 := by decide +kernel

lemma cert_order_839 : (2 : ℕ) ^ 839 ≡ 1 [MOD 26849] := by decide +kernel
lemma cert_divisor_839 : (53699 : ℕ) ∣ 2 ^ 26849 + 1 := by decide +kernel

lemma cert_order_877 : (2 : ℕ) ^ 877 ≡ 1 [MOD 35081] := by decide +kernel
lemma cert_divisor_877 : (70163 : ℕ) ∣ 2 ^ 35081 + 1 := by decide +kernel

lemma cert_order_911 : (2 : ℕ) ^ 911 ≡ 1 [MOD 1823] := by decide +kernel
lemma cert_divisor_911 : (43753 : ℕ) ∣ 2 ^ 1823 + 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The fixed ternary source and the binary source cannot both fit in a
balance with simple odd primes for the listed divisors of the index. -/
theorem balance_index_exclusions {a k : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (shape : a + 1 = 2 ^ k) (odd : Odd a) :
    ∀ j ∈ ({33, 34, 47, 74, 81, 86, 233, 239, 263, 397, 431, 593, 683, 719, 743, 839, 877, 911} : Finset ℕ), ¬ j ∣ k := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close, seed, unique, _, _, squareFree, ternary, ternaryUnique⟩ := facts hP hK E
  have child {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ∉ ({3} : Finset ℕ))
      (hp : p ∈ P) (hd : q ∣ p + 1) : q ∈ P := close q hq hq2 hq3 p hp hd
  have seedPrime {j d q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ∉ ({3} : Finset ℕ))
      (order : (2 : ℕ) ^ j ≡ 1 [MOD d]) (witness : q ∣ 2 ^ d + 1) (hd : j ∣ k) : q ∈ P :=
    seed q hq hq2 hq3 (index_seed shape odd order witness hd)
  have p67 := ternary 67 (by norm_num) (by decide) (by decide) (by decide)
  have p661 := ternary 661 (by norm_num) (by decide) (by decide) (by decide)
  have p331 := child (by norm_num : Nat.Prime 331) (by decide) (by decide) p661 (by decide)
  have p83 := child (by norm_num : Nat.Prime 83) (by decide) (by decide) p331 (by decide)
  intro j hj hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have p59809 := seedPrime (by norm_num : Nat.Prime 59809) (by decide) (by decide)
      cert_order_33 cert_divisor_33 hdiv
    have p5981 := child (by norm_num : Nat.Prime 5981) (by decide) (by decide) p59809 (by decide)
    have p997 := child (by norm_num : Nat.Prime 997) (by decide) (by decide) p5981 (by decide)
    have p499 := child (by norm_num : Nat.Prime 499) (by decide) (by decide) p997 (by decide)
    exact squareFree 5 (by norm_num) (by decide) (by decide) 499 p499 (by decide)
  · have p262147 := seedPrime (by norm_num : Nat.Prime 262147) (by decide) (by decide)
      cert_order_34 cert_divisor_34 hdiv
    have p65537 := child (by norm_num : Nat.Prime 65537) (by decide) (by decide) p262147 (by decide)
    exact (by decide : (65537 : ℕ) ≠ 661)
      (unique 331 (by norm_num) (by decide) (by decide) 65537 p65537 661 p661 (by decide) (by decide))
  · have p153443 := seedPrime (by norm_num : Nat.Prime 153443) (by decide) (by decide)
      cert_order_47 cert_divisor_47 hdiv
    have p673 := child (by norm_num : Nat.Prime 673) (by decide) (by decide) p153443 (by decide)
    have p337 := child (by norm_num : Nat.Prime 337) (by decide) (by decide) p673 (by decide)
    exact squareFree 13 (by norm_num) (by decide) (by decide) 337 p337 (by decide)
  · have p247531 := seedPrime (by norm_num : Nat.Prime 247531) (by decide) (by decide)
      cert_order_74 cert_divisor_74 hdiv
    have p3257 := child (by norm_num : Nat.Prime 3257) (by decide) (by decide) p247531 (by decide)
    have p181 := child (by norm_num : Nat.Prime 181) (by decide) (by decide) p3257 (by decide)
    exact (by decide : (181 : ℕ) ≠ 83)
      (unique 7 (by norm_num) (by decide) (by decide) 181 p181 83 p83 (by decide) (by decide))
  · have p108907 := seedPrime (by norm_num : Nat.Prime 108907) (by decide) (by decide)
      cert_order_81 cert_divisor_81 hdiv
    have p19 := child (by norm_num : Nat.Prime 19) (by decide) (by decide) p108907 (by decide)
    have p1433 := child (by norm_num : Nat.Prime 1433) (by decide) (by decide) p108907 (by decide)
    have p239 := child (by norm_num : Nat.Prime 239) (by decide) (by decide) p1433 (by decide)
    exact (by decide : (19 : ℕ) ≠ 239)
      (unique 5 (by norm_num) (by decide) (by decide) 19 p19 239 p239 (by decide) (by decide))
  · have p43963 := seedPrime (by norm_num : Nat.Prime 43963) (by decide) (by decide)
      cert_order_86 cert_divisor_86 hdiv
    have p29 := child (by norm_num : Nat.Prime 29) (by decide) (by decide) p43963 (by decide)
    have p379 := child (by norm_num : Nat.Prime 379) (by decide) (by decide) p43963 (by decide)
    exact (by decide : (29 : ℕ) ≠ 379)
      (unique 5 (by norm_num) (by decide) (by decide) 29 p29 379 p379 (by decide) (by decide))
  · have p33577 := seedPrime (by norm_num : Nat.Prime 33577) (by decide) (by decide)
      cert_order_233 cert_divisor_233 hdiv
    have p103 := child (by norm_num : Nat.Prime 103) (by decide) (by decide) p33577 (by decide)
    have p13 := child (by norm_num : Nat.Prime 13) (by decide) (by decide) p103 (by decide)
    exact (by decide : (13 : ℕ) ≠ 83)
      (unique 7 (by norm_num) (by decide) (by decide) 13 p13 83 p83 (by decide) (by decide))
  · have p1067083 := seedPrime (by norm_num : Nat.Prime 1067083) (by decide) (by decide)
      cert_order_239 cert_divisor_239 hdiv
    have p9199 := child (by norm_num : Nat.Prime 9199) (by decide) (by decide) p1067083 (by decide)
    exact squareFree 5 (by norm_num) (by decide) (by decide) 9199 p9199 (by decide)
  · have p520763 := seedPrime (by norm_num : Nat.Prime 520763) (by decide) (by decide)
      cert_order_263 cert_divisor_263 hdiv
    have p43397 := child (by norm_num : Nat.Prime 43397) (by decide) (by decide) p520763 (by decide)
    have p2411 := child (by norm_num : Nat.Prime 2411) (by decide) (by decide) p43397 (by decide)
    exact ternaryUnique 67 (by norm_num) (by decide) (by decide) (by decide) 2411 p2411 (by decide)
  · have p57193 := seedPrime (by norm_num : Nat.Prime 57193) (by decide) (by decide)
      cert_order_397 cert_divisor_397 hdiv
    have p28597 := child (by norm_num : Nat.Prime 28597) (by decide) (by decide) p57193 (by decide)
    have p181 := child (by norm_num : Nat.Prime 181) (by decide) (by decide) p28597 (by decide)
    exact (by decide : (181 : ℕ) ≠ 83)
      (unique 7 (by norm_num) (by decide) (by decide) 181 p181 83 p83 (by decide) (by decide))
  · have p6899 := seedPrime (by norm_num : Nat.Prime 6899) (by decide) (by decide)
      cert_order_431 cert_divisor_431 hdiv
    exact squareFree 5 (by norm_num) (by decide) (by decide) 6899 p6899 (by decide)
  · have p208739 := seedPrime (by norm_num : Nat.Prime 208739) (by decide) (by decide)
      cert_order_593 cert_divisor_593 hdiv
    exact squareFree 7 (by norm_num) (by decide) (by decide) 208739 p208739 (by decide)
  · have p688969 := seedPrime (by norm_num : Nat.Prime 688969) (by decide) (by decide)
      cert_order_683 cert_divisor_683 hdiv
    have p68897 := child (by norm_num : Nat.Prime 68897) (by decide) (by decide) p688969 (by decide)
    have p11483 := child (by norm_num : Nat.Prime 11483) (by decide) (by decide) p68897 (by decide)
    have p29 := child (by norm_num : Nat.Prime 29) (by decide) (by decide) p11483 (by decide)
    exact (by decide : (688969 : ℕ) ≠ 29)
      (unique 5 (by norm_num) (by decide) (by decide) 688969 p688969 29 p29 (by decide) (by decide))
  · have p448969 := seedPrime (by norm_num : Nat.Prime 448969) (by decide) (by decide)
      cert_order_719 cert_divisor_719 hdiv
    exact (by decide : (448969 : ℕ) ≠ 67)
      (unique 17 (by norm_num) (by decide) (by decide) 448969 p448969 67 p67 (by decide) (by decide))
  · have p321193 := seedPrime (by norm_num : Nat.Prime 321193) (by decide) (by decide)
      cert_order_743 cert_divisor_743 hdiv
    have p41 := child (by norm_num : Nat.Prime 41) (by decide) (by decide) p321193 (by decide)
    exact (by decide : (41 : ℕ) ≠ 83)
      (unique 7 (by norm_num) (by decide) (by decide) 41 p41 83 p83 (by decide) (by decide))
  · have p53699 := seedPrime (by norm_num : Nat.Prime 53699) (by decide) (by decide)
      cert_order_839 cert_divisor_839 hdiv
    exact squareFree 5 (by norm_num) (by decide) (by decide) 53699 p53699 (by decide)
  · have p70163 := seedPrime (by norm_num : Nat.Prime 70163) (by decide) (by decide)
      cert_order_877 cert_divisor_877 hdiv
    have p1949 := child (by norm_num : Nat.Prime 1949) (by decide) (by decide) p70163 (by decide)
    exact squareFree 5 (by norm_num) (by decide) (by decide) 1949 p1949 (by decide)
  · have p43753 := seedPrime (by norm_num : Nat.Prime 43753) (by decide) (by decide)
      cert_order_911 cert_divisor_911 hdiv
    have p167 := child (by norm_num : Nat.Prime 167) (by decide) (by decide) p43753 (by decide)
    exact (by decide : (167 : ℕ) ≠ 83)
      (unique 7 (by norm_num) (by decide) (by decide) 167 p167 83 p83 (by decide) (by decide))

/-- Eighteen excluded divisors of the Fermat index, including twelve prime
indices greater than 59. -/
theorem index_exclusions {n k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (three : n.factorization 3 = 11) (hk : 0 < k)
    (shape : padicValNat 2 n + 1 = 2 ^ k) :
    ∀ j ∈ ({33, 34, 47, 74, 81, 86, 233, 239, 263, 397, 431, 593, 683, 719, 743, 839, 877, 911} : Finset ℕ), ¬ j ∣ k := by
  have hn := h.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have prime := Nat.prime_of_mem_primeFactors hp
    have hpos := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have hnot : ¬ 2 ≤ n.factorization p := fun hle =>
      h3 ((repeated p).mp ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn).mpr hle⟩)
    omega
  have hd : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hp := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hp (by decide) simple
  rw [three, Nat.factorization_def n Nat.prime_two] at E
  have odd : Odd (padicValNat 2 n) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ] at shape
    exact Nat.odd_iff.mpr (by omega)
  exact balance_index_exclusions hP E shape odd

end FermatPredecessorDivisors
