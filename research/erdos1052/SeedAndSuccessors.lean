import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! The dyadic seed supplies exactly one factor of 17. The rest of the
17-part of the balance must come from successors of simple odd primes. -/

namespace Repeated17Suppliers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_quot_mod one_add_pow_dvd_of_odd_mul)

theorem seed_and_successors {a t : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : a % 8 = 4)
    (balance : (2 ^ a + 1) * (1 + 17 ^ (t + 1)) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ (t + 1) * ∏ p ∈ P, p) :
    ∃ Q : ℕ, 2 ^ a + 1 = 17 * Q ∧ ¬ 17 ∣ Q ∧
      17 ^ t ∣ ∏ p ∈ P, (p + 1) := by
  have prime17 : Nat.Prime 17 := by decide
  have only17 : ∀ c : ℕ, c.Prime → c ∣ 17 ^ (t + 1) → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc prime17).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, seed, _, _, _, squareFree, _, _⟩ := facts hP only17 balance
  have h17 : ¬ 17 ∣ a := by
    intro hd
    have lift := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 68) (e := a) (by omega)
    have witness : 354689 ∣ 1 + 2 ^ a :=
      (by decide : 354689 ∣ 1 + 2 ^ 68).trans lift
    have hmem := seed 354689 (by norm_num) (by decide) (by decide)
      (by simpa only [Nat.add_comm 1] using witness)
    exact squareFree 3 (by decide) (by decide) (by decide) 354689 hmem (by decide)
  have oddM : Odd (a / 4) := ⟨a / 8, by omega⟩
  obtain ⟨Q, hQ, hr⟩ := exists_quot_mod (z := 16) oddM
  have decomp : 2 ^ a + 1 = 17 * Q := by
    calc
      2 ^ a + 1 = ((2 ^ 4) ^ (a / 4)) + 1 := by
        rw [← pow_mul, show 4 * (a / 4) = a by omega]
      _ = 17 * Q := by simpa only [Nat.add_comm 1] using hQ
  have hQ17 : ¬ 17 ∣ Q := by
    change Q % 17 = a / 4 % 17 at hr
    omega
  have hseed17 : ¬ 17 ∣ 1 + 17 ^ (t + 1) := by
    rw [pow_succ]
    omega
  have hc1 := prime17.coprime_iff_not_dvd.mpr hQ17
  have hc2 := prime17.coprime_iff_not_dvd.mpr hseed17
  have hc : Nat.Coprime (17 ^ t) (Q * (1 + 17 ^ (t + 1))) :=
    (hc1.mul_right hc2).pow_left t
  have eq : 17 * (Q * (1 + 17 ^ (t + 1)) * ∏ p ∈ P, (p + 1)) =
      17 * (2 ^ (a + 1) * 17 ^ t * ∏ p ∈ P, p) := by
    calc
      _ = (2 ^ a + 1) * (1 + 17 ^ (t + 1)) * ∏ p ∈ P, (p + 1) := by rw [decomp]; ring
      _ = _ := balance
      _ = _ := by rw [pow_succ (17 : ℕ) t]; ring
  have cancel := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 17) eq
  refine ⟨Q, decomp, hQ17, hc.dvd_of_dvd_mul_left ?_⟩
  rw [cancel]
  exact (dvd_mul_left (17 ^ t) (2 ^ (a + 1))).mul_right _

end Repeated17Suppliers
