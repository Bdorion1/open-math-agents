import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Uniform cutoff bounds for Dirichlet series and logarithmic moments

Absolute convergence at a real reference point gives a bound for the
discarded tail on every closed half-plane further to the right.
-/

namespace BSDCutoff

/-- If absolute convergence holds at `σ`, the tail starting at `N` on
`re s ≥ σ + δ` is bounded by the total mass at `σ` times `N ^ (-δ)`. -/
theorem lseries_norm_tail_le {f : ℕ → ℂ} {σ δ : ℝ} {s : ℂ} {N : ℕ}
    (hf : LSeriesSummable f (σ : ℂ)) (hN : 0 < N) (hδ : 0 ≤ δ)
    (hs : σ + δ ≤ s.re) :
    (∑' n : ℕ, ‖LSeries.term f s (N + n)‖) ≤
      (N : ℝ) ^ (-δ) * ∑' n : ℕ, ‖LSeries.term f (σ : ℂ) n‖ := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hshift : Function.Injective (fun n : ℕ => N + n) :=
    fun _ _ h => Nat.add_left_cancel h
  have hbase : Summable (fun n : ℕ => ‖LSeries.term f (σ : ℂ) n‖) := hf.norm
  have hmajorant : Summable (fun n : ℕ =>
      (N : ℝ) ^ (-δ) * ‖LSeries.term f (σ : ℂ) (N + n)‖) :=
    (hbase.comp_injective hshift).mul_left _
  have hpoint (n : ℕ) : ‖LSeries.term f s (N + n)‖ ≤
      (N : ℝ) ^ (-δ) * ‖LSeries.term f (σ : ℂ) (N + n)‖ := by
    have hm : 0 < N + n := by omega
    have hmreal : 0 < ((N + n : ℕ) : ℝ) := by exact_mod_cast hm
    have hNm : (N : ℝ) ≤ ((N + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N n
    calc
      ‖LSeries.term f s (N + n)‖ ≤ ‖LSeries.term f ((σ + δ : ℝ) : ℂ) (N + n)‖ :=
        LSeries.norm_term_le_of_re_le_re f (by simpa only [Complex.ofReal_re] using hs) _
      _ = ((N + n : ℕ) : ℝ) ^ (-δ) * ‖LSeries.term f (σ : ℂ) (N + n)‖ := by
        simp only [LSeries.norm_term_eq, if_neg hm.ne', Complex.ofReal_re,
          Real.rpow_add hmreal, Real.rpow_neg hmreal.le]
        rw [div_mul_eq_div_div, div_eq_mul_inv (_ / _), mul_comm]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hNreal hNm (neg_nonpos.mpr hδ))
          (norm_nonneg _)
  have htail : Summable (fun n : ℕ => ‖LSeries.term f s (N + n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hmajorant
  calc
    (∑' n : ℕ, ‖LSeries.term f s (N + n)‖) ≤
        ∑' n : ℕ, (N : ℝ) ^ (-δ) * ‖LSeries.term f (σ : ℂ) (N + n)‖ :=
      htail.tsum_le_tsum hpoint hmajorant
    _ = (N : ℝ) ^ (-δ) * ∑' n : ℕ, ‖LSeries.term f (σ : ℂ) (N + n)‖ :=
      tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((hbase.comp_injective hshift).tsum_le_tsum_of_inj _ hshift
        (fun _ _ => norm_nonneg _) (fun _ => le_rfl) hbase) (Real.rpow_nonneg hNreal.le _)

/-- The cutoff estimate applies to every logarithmic moment for any
reference point strictly above the original abscissa of convergence. -/
theorem log_moment_norm_tail_le {f : ℕ → ℂ} {σ δ : ℝ} {s : ℂ} {N : ℕ}
    (k : ℕ) (hf : LSeries.abscissaOfAbsConv f < (σ : EReal))
    (hN : 0 < N) (hδ : 0 ≤ δ) (hs : σ + δ ≤ s.re) :
    (∑' n : ℕ, ‖LSeries.term (LSeries.logMul^[k] f) s (N + n)‖) ≤
      (N : ℝ) ^ (-δ) * ∑' n : ℕ, ‖LSeries.term (LSeries.logMul^[k] f) (σ : ℂ) n‖ := by
  apply lseries_norm_tail_le _ hN hδ hs
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  simpa only [LSeries.absicssaOfAbsConv_logPowMul, Complex.ofReal_re] using hf

/-- Uniform bound for the error from approximating a derivative by
its first `N` logarithmic Dirichlet terms. -/
theorem iteratedDeriv_cutoff_error_le {f : ℕ → ℂ} {σ δ : ℝ} {s : ℂ} {N : ℕ}
    (k : ℕ) (hf : LSeries.abscissaOfAbsConv f < (σ : EReal))
    (hN : 0 < N) (hδ : 0 ≤ δ) (hs : σ + δ ≤ s.re) :
    ‖iteratedDeriv k (LSeries f) s -
        (-1 : ℂ) ^ k * ∑ n ∈ Finset.range N, LSeries.term (LSeries.logMul^[k] f) s n‖ ≤
      (N : ℝ) ^ (-δ) * ∑' n : ℕ, ‖LSeries.term (LSeries.logMul^[k] f) (σ : ℂ) n‖ := by
  have hσ : σ ≤ s.re := le_trans (le_add_of_nonneg_right hδ) hs
  have hfs : LSeries.abscissaOfAbsConv f < (s.re : EReal) :=
    hf.trans_le (EReal.coe_le_coe_iff.mpr hσ)
  have hsum : LSeriesSummable (LSeries.logMul^[k] f) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (by simpa only [LSeries.absicssaOfAbsConv_logPowMul] using hfs)
  have hsplit : LSeries (LSeries.logMul^[k] f) s =
      (∑ n ∈ Finset.range N, LSeries.term (LSeries.logMul^[k] f) s n) +
        ∑' n : ℕ, LSeries.term (LSeries.logMul^[k] f) s (N + n) := by
    simpa only [LSeries, Nat.add_comm] using (hsum.sum_add_tsum_nat_add N).symm
  rw [LSeries_iteratedDeriv k hfs, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, hsplit, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm (hsum.norm.comp_injective
    (fun _ _ h => Nat.add_left_cancel h))).trans (log_moment_norm_tail_le k hf hN hδ hs)

end BSDCutoff

#print axioms BSDCutoff.iteratedDeriv_cutoff_error_le
