import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction

/-!
# Mellin transform of a smoothed Dirichlet series

Absolute convergence of the Dirichlet series is sufficient to interchange
the Mellin integral and the sum. This separates the Dirichlet coefficients
from the proof of the Mellin transform of the smoothing kernel.
-/

namespace BSDMellin

open Complex Filter MeasureTheory Set
open scoped Topology ENNReal

private theorem integrable_sum_of_integral_norm {F : ℕ → ℝ → ℂ} {μ : Measure ℝ}
    (hF : ∀ n, Integrable (F n) μ)
    (hSum : Summable (fun n ↦ ∫ x, ‖F n x‖ ∂μ)) :
    Integrable (fun x ↦ ∑' n, F n x) μ := by
  have hFinite : (∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ) ≠ ∞ := by
    have hpos (n : ℕ) : 0 ≤ ∫ x, ‖F n x‖ ∂μ :=
      integral_nonneg fun x ↦ norm_nonneg _
    have hEq (n : ℕ) : (∫⁻ x, ‖F n x‖ₑ ∂μ) = ‖∫ x, ‖F n x‖ ∂μ‖ₑ := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hF n)]
      simp [Real.enorm_eq_ofReal, hpos]
    rw [funext hEq]
    exact tsum_enorm_ne_top_iff_summable_norm.mpr hSum.abs
  have hae : ∀ᵐ x ∂μ, Summable (fun n ↦ ‖F n x‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (le_refl (1 : ℝ≥0∞)) (fun n ↦ (hF n).1)
    simpa only [eLpNorm_one_eq_lintegral_enorm] using hFinite
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n x ↦ ∑ i ∈ Finset.range n, F i x)
    (fun n ↦ by
      simpa only [← Finset.sum_apply] using
        Finset.aestronglyMeasurable_sum (Finset.range n) (fun i _ ↦ (hF i).1)) ?_, ?_⟩
  · filter_upwards [hae] with x hx
    exact hx.of_norm.hasSum.tendsto_sum_nat
  · rw [hasFiniteIntegral_iff_enorm]
    calc
      (∫⁻ x, ‖∑' n, F n x‖ₑ ∂μ) ≤ ∫⁻ x, ∑' n, ‖F n x‖ₑ ∂μ := by
        exact lintegral_mono fun _ ↦ enorm_tsum_le_tsum_enorm
      _ = ∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ :=
        lintegral_tsum (fun n ↦ (hF n).1.enorm)
      _ < ∞ := hFinite.lt_top

private theorem norm_mellin_scaled (W : ℝ → ℂ) (s : ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * W (a * t)‖) =
      a ^ (-s.re) * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * W t‖ := by
  let H : ℝ → ℝ := fun t ↦ ‖(t : ℂ) ^ (s - 1) * W t‖
  calc
    _ = ∫ t in Ioi (0 : ℝ), a ^ (1 - s.re) * H (a * t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      dsimp [H]
      rw [ofReal_mul, mul_cpow_ofReal_nonneg ha.le ht'.le, mul_assoc, norm_mul ((a : ℂ) ^ (s - 1)),
        norm_cpow_eq_rpow_re_of_pos ha, Complex.sub_re, Complex.one_re, ← mul_assoc,
        ← Real.rpow_add ha, show 1 - s.re + (s.re - 1) = 0 by ring, Real.rpow_zero, one_mul]
    _ = a ^ (1 - s.re) * (a⁻¹ * ∫ t in Ioi (0 : ℝ), H t) := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi H 0 ha, mul_zero, smul_eq_mul]
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ha,
        show 1 - s.re + -1 = -s.re by ring]

/-- Smooth a Dirichlet series by dilates of a common Mellin kernel. -/
theorem hasMellin_dirichlet_smooth {f : ℕ → ℂ} (hf₀ : f 0 = 0) {W : ℝ → ℂ} {s : ℂ}
    (hf : LSeriesSummable f s) (hW : MellinConvergent W s) :
    HasMellin (fun x : ℝ ↦ ∑' n : ℕ, f n * W ((n : ℝ) * x)) s
      (mellin W s * LSeries f s) := by
  let F : ℕ → ℝ → ℂ := fun n t ↦ (t : ℂ) ^ (s - 1) * (f n * W ((n : ℝ) * t))
  have hF (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst n
      simp [F, hf₀]
    · have ha : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hscale := (MellinConvergent.comp_mul_left ha).mpr hW
      simpa only [MellinConvergent, smul_eq_mul, F] using hscale.const_smul (f n)
  have hNorm (n : ℕ) : (∫ t in Ioi (0 : ℝ), ‖F n t‖) =
      ‖LSeries.term f s n‖ * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * W t‖ := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst n
      simp [F, hf₀]
    · have ha : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      simp_rw [F, mul_left_comm _ (f n), norm_mul (f n), integral_const_mul]
      rw [norm_mellin_scaled W s ha, LSeries.norm_term_eq, if_neg hn.ne',
        Real.rpow_neg ha.le, div_eq_mul_inv, mul_assoc]
  have hSum : Summable (fun n ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
    simp_rw [hNorm]
    exact hf.norm.mul_right _
  have hInt (n : ℕ) : (∫ t in Ioi (0 : ℝ), F n t) =
      mellin W s * LSeries.term f s n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst n
      simp [F, hf₀]
    · have ha : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      change mellin (fun x : ℝ ↦ f n • W ((n : ℝ) * x)) s = _
      rw [mellin_const_smul, mellin_comp_mul_left _ _ ha, smul_eq_mul,
        Complex.ofReal_natCast, Complex.cpow_neg, LSeries.term_of_ne_zero hn.ne',
        div_eq_mul_inv]
      ring
  have hPoint : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) *
      (∑' n : ℕ, f n * W ((n : ℝ) * t))) = fun t ↦ ∑' n, F n t := by
    funext t
    rw [← tsum_mul_left]
  constructor
  · rw [MellinConvergent]
    simp only [smul_eq_mul, hPoint]
    exact integrable_sum_of_integral_norm hF hSum
  · rw [mellin]
    simp only [smul_eq_mul, hPoint]
    rw [← integral_tsum_of_summable_integral_norm hF hSum]
    simp_rw [hInt]
    rw [tsum_mul_left]
    rfl

private noncomputable def expKernel (t : ℝ) : ℂ := Real.exp (-t)

private theorem hasMellin_expKernel {s : ℂ} (hs : 0 < s.re) :
    HasMellin expKernel s (Gamma s) := by
  constructor
  · simpa only [MellinConvergent, expKernel, smul_eq_mul, mul_comm] using
      Complex.GammaIntegral_convergent hs
  · rw [Gamma_eq_integral hs]
    simp only [Complex.GammaIntegral, mellin, expKernel, smul_eq_mul, mul_comm]

private noncomputable def logGammaWeight (s : ℂ) (u : ℝ) : ℂ :=
  Complex.exp ((u : ℂ) * s) * expKernel (Real.exp u)

private theorem cpow_ofReal_exp (u : ℝ) (s : ℂ) :
    ((Real.exp u : ℝ) : ℂ) ^ s = Complex.exp ((u : ℂ) * s) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← ofReal_log (Real.exp_pos u).le, Real.log_exp]

private theorem logGamma_change (s : ℂ) (u : ℝ) :
    |Real.exp u| • (((Real.exp u : ℝ) : ℂ) ^ (s - 1) * expKernel (Real.exp u)) =
      logGammaWeight s u := by
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, ← mul_assoc, logGammaWeight,
    ← cpow_ofReal_exp]
  nth_rewrite 1 [← cpow_one ((Real.exp u : ℝ) : ℂ)]
  rw [← cpow_add _ _ (ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    show 1 + (s - 1) = s by ring]

private theorem integrable_logGammaWeight {s : ℂ} (hs : 0 < s.re) :
    Integrable (logGammaWeight s) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := Real.exp) (f' := Real.exp) (s := (univ : Set ℝ)) MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * expKernel t)
  rw [Set.image_univ, Real.range_exp] at h
  have hI := (hasMellin_expKernel hs).1
  rw [MellinConvergent] at hI
  simpa only [logGamma_change, integrableOn_univ] using h.mp (by simpa only [smul_eq_mul] using hI)

private theorem integral_logGammaWeight {s : ℂ} (hs : 0 < s.re) :
    (∫ u, logGammaWeight s u) = Gamma s := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (f := Real.exp) (f' := Real.exp) (s := (univ : Set ℝ)) MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * expKernel t)
  rw [Set.image_univ, Real.range_exp] at h
  have hΓ := (hasMellin_expKernel hs).2
  rw [mellin] at hΓ
  rw [← hΓ]
  simpa only [logGamma_change, Measure.restrict_univ, smul_eq_mul] using h.symm

private theorem prod_logGammaWeight {m : ℕ} (s : ℂ) (u : Fin m → ℝ) :
    (∏ i, logGammaWeight s (u i)) =
      (((Real.exp (-(∑ i, u i)) : ℝ) : ℂ) ^ (-s)) *
        (Real.exp (-(∑ i, Real.exp (u i))) : ℂ) := by
  simp only [logGammaWeight, expKernel, Finset.prod_mul_distrib, ← Complex.exp_sum,
    ← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib, cpow_ofReal_exp,
    Complex.ofReal_neg, neg_mul_neg, ← Finset.sum_mul, Complex.ofReal_sum]

/-- The smoothing kernel with `m` logarithmic integration variables, as in
the number-field continuation reductions #122773 and #124448. -/
noncomputable def gammaKernel (m : ℕ) (t : ℝ) : ℝ :=
  ∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))

/-- The Mellin transform of the explicit smoothing kernel is a power of Gamma. -/
theorem hasMellin_gammaKernel (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t ↦ (gammaKernel m t : ℂ)) s (Gamma s ^ (m + 1)) := by
  let A (u : Fin m → ℝ) := Real.exp (-(∑ i, u i))
  let B (u : Fin m → ℝ) := Real.exp (-(∑ i, Real.exp (u i)))
  let F (u : Fin m → ℝ) (t : ℝ) := (t : ℂ) ^ (s - 1) * ((B u : ℂ) * expKernel (A u * t))
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hA (u) : 0 < A u := Real.exp_pos _
  have hprod (u) : (∏ i, logGammaWeight s (u i)) =
      (A u : ℂ) ^ (-s) * (B u : ℂ) := prod_logGammaWeight s u
  have hrow (u) : Integrable (F u) ν := by
    have h := (MellinConvergent.comp_mul_left (hA u)).mpr (hasMellin_expKernel hs).1
    simpa only [MellinConvergent, IntegrableOn, smul_eq_mul, F, ν] using h.const_smul (B u : ℂ)
  have hnorm (u) : (∫ t, ‖F u t‖ ∂ν) =
      ‖∏ i, logGammaWeight s (u i)‖ *
        ∫ t, ‖(t : ℂ) ^ (s - 1) * expKernel t‖ ∂ν := by
    simp_rw [F, mul_left_comm _ (B u : ℂ), norm_mul (B u : ℂ), integral_const_mul, ν]
    rw [norm_mellin_scaled expKernel s (hA u), hprod, norm_mul,
      norm_cpow_eq_rpow_re_of_pos (hA u), Complex.neg_re]
    ring
  have hprodI : Integrable (fun u : Fin m → ℝ ↦ ∏ i, logGammaWeight s (u i)) := by
    exact Integrable.fintype_prod (f := fun _ : Fin m ↦ logGammaWeight s)
      (fun _ ↦ integrable_logGammaWeight hs)
  have hFM : Measurable (Function.uncurry F) := by
    dsimp [Function.uncurry, F, A, B, expKernel]
    fun_prop
  have hF : Integrable (Function.uncurry F) (volume.prod ν) := by
    apply (integrable_prod_iff hFM.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hrow, ?_⟩
    simp_rw [Function.uncurry, hnorm]
    exact hprodI.norm.mul_const _
  have hCol (t : ℝ) : (∫ u, F u t) = (t : ℂ) ^ (s - 1) * (gammaKernel m t : ℂ) := by
    simp only [F, integral_const_mul]
    congr 1
    rw [gammaKernel, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with u
    dsimp [A, B, expKernel]
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hrowInt (u) : (∫ t, F u t ∂ν) = (∏ i, logGammaWeight s (u i)) * Gamma s := by
    change mellin (fun t ↦ (B u : ℂ) • expKernel (A u * t)) s = _
    rw [mellin_const_smul, mellin_comp_mul_left _ _ (hA u), (hasMellin_expKernel hs).2,
      hprod, smul_eq_mul]
    ring
  constructor
  · rw [MellinConvergent]
    simp only [smul_eq_mul, ← hCol]
    exact hF.integral_prod_right
  · rw [mellin]
    simp only [smul_eq_mul, ← hCol]
    change (∫ t : ℝ, (∫ u : Fin m → ℝ, F u t) ∂ν) = _
    rw [← integral_integral_swap hF]
    simp_rw [hrowInt, integral_mul_const]
    rw [integral_fintype_prod_volume_eq_pow (logGammaWeight s), Fintype.card_fin,
      integral_logGammaWeight hs, pow_succ]

/-- Mellin evaluation of the smoothed Dirichlet series for any number of
logarithmic integration variables. -/
theorem hasMellin_dirichlet_gammaKernel (m : ℕ) {f : ℕ → ℂ} (hf₀ : f 0 = 0) {s : ℂ}
    (hf : LSeriesSummable f s) (hs : 0 < s.re) :
    HasMellin (fun x : ℝ ↦ ∑' n : ℕ, f n * (gammaKernel m ((n : ℝ) * x) : ℂ)) s
      (Gamma s ^ (m + 1) * LSeries f s) := by
  have hW := hasMellin_gammaKernel m hs
  simpa only [hW.2] using
    (hasMellin_dirichlet_smooth (W := fun t ↦ (gammaKernel m t : ℂ)) hf₀ hf hW.1)

private theorem pow_mul_exp_neg_le_factorial {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    y ^ k * Real.exp (-y) ≤ (k.factorial : ℝ) := by
  have hk : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h := (div_le_iff₀ hk).mp (Real.pow_div_factorial_le_exp y hy k)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos y)).mpr
  simpa only [mul_comm] using h

theorem gammaKernel_nonneg (m : ℕ) (t : ℝ) : 0 ≤ gammaKernel m t :=
  integral_nonneg (fun _ ↦ (Real.exp_pos _).le)

/-- A positive integer power gives a global decay bound for the Gamma kernel. -/
private theorem gammaKernel_le_pow (m k : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    gammaKernel m t ≤
      ((k.factorial : ℝ) * ∫ u : Fin m → ℝ, ‖∏ i, logGammaWeight (k : ℂ) (u i)‖) / t ^ k := by
  let A (u : Fin m → ℝ) := Real.exp (-(∑ i, u i))
  let B (u : Fin m → ℝ) := Real.exp (-(∑ i, Real.exp (u i)))
  let M (u : Fin m → ℝ) := ‖∏ i, logGammaWeight (k : ℂ) (u i)‖
  have hA (u) : 0 < A u := Real.exp_pos _
  have hB (u) : 0 < B u := Real.exp_pos _
  have hM (u) : M u = B u / A u ^ k := by
    dsimp only [M]
    rw [prod_logGammaWeight, norm_mul, ← show A u = Real.exp (-(∑ i, u i)) by rfl,
      ← show B u = Real.exp (-(∑ i, Real.exp (u i))) by rfl,
      norm_cpow_eq_rpow_re_of_pos (hA u), Complex.neg_re, Complex.natCast_re,
      Real.rpow_neg (hA u).le, Real.rpow_natCast, Complex.norm_real, Real.norm_of_nonneg (hB u).le,
      div_eq_mul_inv, mul_comm]
  have hI : Integrable M := by
    apply Integrable.norm
    exact Integrable.fintype_prod (f := fun _ : Fin m ↦ logGammaWeight (k : ℂ))
      (fun _ ↦ integrable_logGammaWeight (by simpa only [Complex.natCast_re, Nat.cast_pos] using hk))
  have hMajor : Integrable (fun u ↦ (k.factorial : ℝ) / t ^ k * M u) :=
    hI.const_mul _
  have hEq : gammaKernel m t = ∫ u, B u * Real.exp (-(t * A u)) := by
    unfold gammaKernel
    congr 1 with u
    simp only [A, B, ← Real.exp_add]
    congr 1
    ring
  have hpoint (u : Fin m → ℝ) :
      B u * Real.exp (-(t * A u)) ≤ (k.factorial : ℝ) / t ^ k * M u := by
    have h := pow_mul_exp_neg_le_factorial (mul_nonneg ht.le (hA u).le) k
    have hp : 0 < t ^ k * A u ^ k :=
      mul_pos (pow_pos ht _) (pow_pos (hA u) _)
    have h' : Real.exp (-(t * A u)) ≤ (k.factorial : ℝ) / (t ^ k * A u ^ k) := by
      apply (le_div_iff₀ hp).mpr
      simpa only [mul_pow, mul_comm] using h
    rw [hM u]
    calc
      _ ≤ B u * ((k.factorial : ℝ) / (t ^ k * A u ^ k)) :=
        mul_le_mul_of_nonneg_left h' (hB u).le
      _ = _ := by
        rw [div_mul_eq_div_div]
        ring
  have hKernel : Integrable (fun u ↦ B u * Real.exp (-(t * A u))) := by
    refine hMajor.mono' ?_ (Eventually.of_forall fun u ↦ ?_)
    · dsimp [A, B]
      fun_prop
    · rw [Real.norm_of_nonneg (mul_nonneg (hB u).le (Real.exp_pos _).le)]
      exact hpoint u
  rw [hEq]
  calc
    _ ≤ ∫ u, (k.factorial : ℝ) / t ^ k * M u := integral_mono hKernel hMajor hpoint
    _ = _ := by rw [integral_const_mul]; ring

/-- The smoothed Dirichlet series decays faster than every fixed power
when its coefficients converge absolutely at each sufficiently large integer. -/
theorem dirichlet_gammaKernel_isBigO (m : ℕ) {f : ℕ → ℂ} (hf₀ : f 0 = 0)
    (hf : ∀ k : ℕ, 2 ≤ k → LSeriesSummable f (k : ℂ)) (r : ℝ) :
    (fun x : ℝ ↦ ∑' n : ℕ, f n * (gammaKernel m ((n : ℝ) * x) : ℂ))
      =O[atTop] (fun x : ℝ ↦ x ^ r) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (-r))
  have hk₂ : 2 ≤ k := by
    exact_mod_cast ((le_max_left (2 : ℝ) (-r)).trans hk.le)
  have hk₀ : 0 < k := by omega
  have hkr : -(k : ℝ) ≤ r := by linarith [le_max_right (2 : ℝ) (-r)]
  let C : ℝ := (k.factorial : ℝ) * ∫ u : Fin m → ℝ, ‖∏ i, logGammaWeight (k : ℂ) (u i)‖
  let T : ℝ := ∑' n : ℕ, ‖LSeries.term f (k : ℂ) n‖
  have hC : 0 ≤ C :=
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hT : 0 ≤ T := tsum_nonneg (fun _ ↦ norm_nonneg _)
  apply Asymptotics.IsBigO.of_bound (C * T)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpoint (n : ℕ) : ‖f n * (gammaKernel m ((n : ℝ) * x) : ℂ)‖ ≤
      C / x ^ k * ‖LSeries.term f (k : ℂ) n‖ := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst n
      simp [hf₀]
    · have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gammaKernel_nonneg _ _)]
      calc
        _ ≤ ‖f n‖ * (C / ((n : ℝ) * x) ^ k) :=
          mul_le_mul_of_nonneg_left (gammaKernel_le_pow m k hk₀ (mul_pos hn' hx')) (norm_nonneg _)
        _ = _ := by
          rw [LSeries.norm_term_eq, if_neg hn.ne', Complex.natCast_re, Real.rpow_natCast,
            mul_pow, div_mul_eq_div_div]
          ring
  calc
    _ ≤ (C / x ^ k) * T :=
      tsum_of_norm_bounded (((hf k hk₂).norm.hasSum).mul_left _) hpoint
    _ = (C * T) * x ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg hx'.le, Real.rpow_natCast]
      ring
    _ ≤ (C * T) * ‖x ^ r‖ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx'.le _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hkr) (mul_nonneg hC hT)

/-- Analytic inputs for the small-argument continuation reduction (#124448).
For elliptic-curve Dirichlet coefficients, set `d` to the number-field degree. -/
theorem dirichlet_gammaKernel_data (d : ℕ) (hd : 0 < d) {f : ℕ → ℂ} (hf₀ : f 0 = 0)
    (hf : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable f s) :
    let θ := fun x : ℝ ↦ ∑' n : ℕ, f n * (gammaKernel (d - 1) ((n : ℝ) * x) : ℂ)
    LocallyIntegrableOn θ (Ioi 0) ∧
      (∀ r : ℝ, θ =O[atTop] (fun x : ℝ ↦ x ^ r)) ∧
      ∀ s : ℂ, 3 / 2 < s.re → HasMellin θ s (Gamma s ^ d * LSeries f s) := by
  intro θ
  have hM (s : ℂ) (hs : 3 / 2 < s.re) : HasMellin θ s (Gamma s ^ d * LSeries f s) := by
    simpa only [Nat.sub_add_cancel hd] using
      (hasMellin_dirichlet_gammaKernel (d - 1) hf₀ (hf s hs) (by linarith))
  refine ⟨?_, dirichlet_gammaKernel_isBigO (d - 1) hf₀ (fun k hk ↦ hf k ?_), hM⟩
  · have h := (hM 2 (by norm_num)).1
    have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * θ t) (Ioi 0) := by
      simpa only [MellinConvergent, show (2 : ℂ) - 1 = 1 by norm_num, cpow_one,
        smul_eq_mul] using h
    have hInv : ContinuousOn (fun t : ℝ ↦ (t : ℂ)⁻¹) (Ioi 0) :=
      continuous_ofReal.continuousOn.inv₀ fun t ht ↦ ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
    refine (hint.locallyIntegrableOn.continuousOn_mul hInv isOpen_Ioi.isLocallyClosed).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'), one_mul]
  · rw [Complex.natCast_re]
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith

/-- Number-field form of the Mellin and decay data used by the continuation reduction. -/
theorem weierstrass_gammaKernel_data {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K)
    (hW : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n ↦ (W.LFunction n : ℂ)) s) :
    let d := Module.finrank ℚ K
    let kernel := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (W.LFunction n : ℂ) * (kernel (n * x) : ℂ)
    LocallyIntegrableOn θ (Ioi 0) ∧ (∀ r : ℝ, θ =O[atTop] (fun x ↦ x ^ r)) ∧
      ∀ s : ℂ, 3 / 2 < s.re → HasMellin θ s (Gamma s ^ d * W.LSeries s) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have h0 : (W.LFunction 0 : ℂ) = 0 := by simp
  simpa only [WeierstrassCurve.LSeries, Function.comp_def, gammaKernel] using
    dirichlet_gammaKernel_data (f := fun n ↦ (W.LFunction n : ℂ)) (Module.finrank ℚ K) hd h0 hW

end BSDMellin

#print axioms BSDMellin.hasMellin_dirichlet_gammaKernel
#print axioms BSDMellin.weierstrass_gammaKernel_data
