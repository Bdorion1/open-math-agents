import Mathlib

namespace ProgressionCutoffs

/-- Removing a carry-free units digit preserves prime divisibility. -/
theorem stripDigit {p q i : ℕ} (hp : p.Prime) (hi : 2 * i < p) :
    p ∣ (p*q+i).centralBinom ↔ p ∣ q.centralBinom := by
  let _ : Fact p.Prime := ⟨hp⟩
  have divPart (u v : ℕ) (hv : v < p) : (p*u+v)/p = u := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hv, Nat.zero_add]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 2*(p*q+i)) (k := p*q+i) (p := p)
  have rearrange : 2*(p*q+i) = p*(2*q)+2*i := by ring
  rw [rearrange, Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show i < p by omega),
      divPart _ _ hi, divPart _ _ (by omega)] at h
  have hm : (p*q+i).centralBinom % p =
      ((2*i).choose i * q.centralBinom) % p := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, rearrange]
    exact h
  have hc := hp.coprime_choose_of_lt hi (show i ≤ 2*i by omega)
  have swap : p ∣ (p*q+i).centralBinom ↔ p ∣ (2*i).choose i * q.centralBinom := by
    simp only [Nat.dvd_iff_mod_eq_zero, hm]
  exact swap.trans ⟨fun hd => hc.dvd_of_dvd_mul_left hd, fun hd => hd.mul_left _⟩

/-- Any prescribed positive number of low zero digits can also be removed. -/
theorem stripPower {p q i : ℕ} (hp : p.Prime) (hi : 2*i < p) (e : ℕ) :
    p ∣ (p^(e+1)*q+i).centralBinom ↔ p ∣ q.centralBinom := by
  have zeros (j : ℕ) : p ∣ (p^j*q).centralBinom ↔ p ∣ q.centralBinom := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Nat.mul_assoc]
      have step := stripDigit (q := p^j*q) (i := 0) hp (by omega)
      simpa only [Nat.add_zero] using step.trans ih
  rw [pow_succ', Nat.mul_assoc]
  exact (stripDigit hp hi).trans (zeros e)

/-- A carried endpoint needs a cofactor at least p/2 after removing the whole prime power. -/
theorem cofactorBound {p q i e : ℕ} (hp : p.Prime) (hi : 2*i < p)
    (hd : p ∣ (p^(e+1)*q+i).centralBinom) : p ≤ 2*q := by
  by_contra! small
  have div := (stripPower hp hi e).mp hd
  rw [Nat.centralBinom_eq_two_mul_choose] at div
  exact (hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt small (by omega))) div

end ProgressionCutoffs
#print axioms ProgressionCutoffs.cofactorBound
