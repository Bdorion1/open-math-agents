import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2

/-! If the simple prime 11 supplies 3, absence of 13 would force abundance
below 2. This specializes the path and leaf estimates of the parent reductions. -/
namespace ElevenSupplier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (nx7 nx31 nx61 far_step zleaves_one table_close kk_le)

theorem eleven_forces_thirteen {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 11 ≤ a) (he : 4 ≤ e) (h11 : 11 ∈ P) : 13 ∈ P := by
  classical
  by_contra h13abs
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, unique, _, _, squareFree, _, _⟩ := facts hP hK E
  let β (p : ℕ) : ℚ :=
    if p = 3 then 4/3*(12/11)*(44/42) else
    if p = 7 then 8/7*(182/180) else
    if p = 11 then 12/11*(44/42) else
    if p = 31 then 32/31*(62/61)*(488/486) else
    if p = 61 then 62/61*(488/486) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have bounds (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases h3 : p = 3
    · subst p; norm_num [β]
    by_cases h7 : p = 7
    · subst p; norm_num [β]
    by_cases h11eq : p = 11
    · subst p; norm_num [β]
    by_cases h31 : p = 31
    · subst p; norm_num [β]
    by_cases h61 : p = 61
    · subst p; norm_num [β]
    simp only [β, if_neg h3, if_neg h7, if_neg h11eq, if_neg h31, if_neg h61]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → c ≤ d) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hchanged
    have hpp := (hP p hp).1
    have hb := (bounds p hp).2
    have hcases : c = 3 ∨ c = 7 ∨ c = 11 ∨ c = 31 ∨ c = 61 := by
      by_contra! h
      rcases h with ⟨h3, h7, h11eq, h31, h61⟩
      exact hchanged (by simp [β, h3, h7, h11eq, h31, h61])
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hEq := unique 3 (by norm_num) (by decide) (by decide) p hp 11 h11 hd (by decide)
      subst p
      norm_num [β]
    · rcases nx7 (by decide : 17 ≤ 17) hpp hd
          (squareFree 7 (by norm_num) (by decide) (by decide) p hp) hl with rfl | hfar
      · exact (h13abs hp).elim
      · exact far_step (c := 7) (N := 181) (by decide) hfar hb (by norm_num [β])
    · have lower : 43 ≤ p := by
        by_contra! small
        have table : ∀ j : Fin 43, j.val.Prime → j.val ≠ 2 → ¬ 11 ∣ j.val + 1 := by decide
        exact table ⟨p, small⟩ hpp (hP p hp).2 hd
      exact far_step (c := 11) (N := 43) (by decide) lower hb (by norm_num [β])
    · rcases nx31 (by decide : 17 ≤ 17) hpp hd hl with rfl | hfar
      · norm_num [β]
      · exact far_step (c := 31) (N := 991) (by decide) hfar hb (by norm_num [β])
    · exact far_step (c := 61) (N := 487) (by decide) (nx61 hpp hd) hb (by norm_num [β])
  obtain ⟨L, sub, leaf, master⟩ := master_gen hP hK (by positivity) E β bounds edge
  have pos (x : ℕ) (hx : x ∈ L) : 0 < β x :=
    lt_of_lt_of_le (by positivity) (bounds x (sub hx)).1
  have mers := mersenne_bound β (L.filter (fun x => ¬ 17 ∣ x + 1))
    (fun x hx => (hP x (sub (Finset.mem_filter.mp hx).1)).1)
    (fun x hx => two_pow_of_no_odd_prime (fun c hc h2 hd =>
      (Finset.mem_filter.mp hx).2 ((Finset.mem_singleton.mp (leaf x (Finset.mem_filter.mp hx).1 c hc h2 hd)) ▸ hd)))
    (fun x hx => ⟨pos x (Finset.mem_filter.mp hx).1, (bounds x (sub (Finset.mem_filter.mp hx).1)).2⟩)
    (by norm_num [β])
  have sharp := zleaves_one (z := 17) (s := 3) (q0 := 67) (by norm_num) (by norm_num) (by norm_num)
    (fun k h1 h2 hp => (by decide : ∀ j : Fin 4, 1 ≤ j.val →
      (2 ^ j.val * 17 - 1).Prime → 2 ^ j.val * 17 - 1 = 67) ⟨k, by omega⟩ h1 hp)
    (L := L) (fun x hx => hP x (sub hx))
    (fun x hx c hc h2 hd => Finset.mem_singleton.mp (leaf x hx c hc h2 hd))
  have zw : (∏ x ∈ L.filter (fun x => 17 ∣ x + 1), β x) ≤
      ∏ x ∈ L.filter (fun x => 17 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (pos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (bounds x (sub (Finset.mem_filter.mp hx).1)).2)
  let C : ℚ := (β 3 * β 7 * β 31 * β 127) * (2048/2047)
  have Cpos : 0 ≤ C := by norm_num [C, β]
  have prodBound := mul_le_mul mers (zw.trans sharp)
    (Finset.prod_nonneg fun x hx => (pos x (Finset.mem_filter.mp hx).1).le) Cpos
  rw [mul_comm (∏ x ∈ L.filter (fun x => ¬ 17 ∣ x + 1), β x) _,
    Finset.prod_filter_mul_prod_filter_not] at prodBound
  have master' := master.trans (mul_le_mul_of_nonneg_left prodBound (by positivity))
  exact table_close ha master' (by positivity) (kk_le (by decide : 1 ≤ 17) (le_refl 17) he)
    Cpos (by positivity) (le_refl _) (by norm_num [C, β])

end ElevenSupplier
