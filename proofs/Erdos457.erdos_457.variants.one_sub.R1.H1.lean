import OMAReductions.R_Erdos457_erdos_457_variants_one_sub_R1

/-! Express the shifted product as an ascending factorial. The merged proof credits @ivillar. -/

open Finset Nat

theorem OMA.solution : OMA.R_Erdos457_erdos_457_variants_one_sub_R1.H1 := by
  intro n k
  simpa only [ascFactorial_eq_prod_range, ← Ico_add_one_right_eq_Icc,
    prod_Ico_eq_prod_range, Nat.add_sub_cancel, add_assoc] using
    ascFactorial_eq_factorial_mul_choose n k
