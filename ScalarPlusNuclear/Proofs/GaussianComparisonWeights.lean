import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {ι : Type} [Fintype ι] [Nonempty ι]

private def expSum (β : ℝ) (x : ι → ℝ) : ℝ := ∑ i, Real.exp (β * x i)

private theorem expSum_pos (β : ℝ) (x : ι → ℝ) : 0 < expSum β x :=
  Finset.sum_pos (fun i _ => Real.exp_pos (β * x i)) Finset.univ_nonempty

def gaussianComparisonWeight (β : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (β * x i) / expSum β x

theorem gaussianComparisonWeight_nonneg (β : ℝ) (x : ι → ℝ) (i : ι) :
    0 ≤ gaussianComparisonWeight β x i :=
  div_nonneg (Real.exp_nonneg _) (expSum_pos β x).le

theorem sum_gaussianComparisonWeight (β : ℝ) (x : ι → ℝ) :
    ∑ i, gaussianComparisonWeight β x i = 1 := by
  simp only [gaussianComparisonWeight, ← Finset.sum_div]
  change expSum β x / expSum β x = 1
  exact div_self (expSum_pos β x).ne'

theorem gaussianComparisonWeight_le_one (β : ℝ) (x : ι → ℝ) (i : ι) :
    gaussianComparisonWeight β x i ≤ 1 := by
  rw [← sum_gaussianComparisonWeight β x]
  exact Finset.single_le_sum (fun j _ => gaussianComparisonWeight_nonneg β x j) (Finset.mem_univ i)

theorem continuous_gaussianComparisonWeight (β : ℝ) (i : ι) :
    Continuous (fun x : ι → ℝ => gaussianComparisonWeight β x i) := by
  refine (Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))).div ?_
    (fun x => (expSum_pos β x).ne')
  exact continuous_finsetSum Finset.univ fun j _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply j))

omit [Nonempty ι] in
private theorem hasDerivAt_expSum {x : ℝ → ι → ℝ} {t β : ℝ} {v : ι → ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => expSum β (x s))
      (∑ i, Real.exp (β * x t i) * (β * v i)) t :=
  HasDerivAt.fun_sum (fun i _ => ((hx i).const_mul β).exp)

/-- The derivative of the exponential weights used in Gaussian interpolation. -/
theorem hasDerivAt_gaussianComparisonWeight {x : ℝ → ι → ℝ} {t β : ℝ} {v : ι → ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) (i : ι) :
    HasDerivAt (fun s => gaussianComparisonWeight β (x s) i)
      (β * gaussianComparisonWeight β (x t) i *
        (v i - ∑ j, gaussianComparisonWeight β (x t) j * v j)) t := by
  have hden := (expSum_pos β (x t)).ne'
  apply (((hx i).const_mul β).exp.div (hasDerivAt_expSum hx) hden).congr_deriv
  simp only [gaussianComparisonWeight, div_mul_eq_mul_div, ← Finset.sum_div]
  have hsum : ∑ j, Real.exp (β * x t j) * (β * v j) =
      β * ∑ j, Real.exp (β * x t j) * v j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  field_simp

def gaussianComparisonMaximum (β : ℝ) (x : ι → ℝ) : ℝ :=
  Real.log (expSum β x) / β

theorem continuous_gaussianComparisonMaximum (β : ℝ) :
    Continuous (fun x : ι → ℝ => gaussianComparisonMaximum β x) := by
  have h : Continuous (expSum (ι := ι) β) := continuous_finsetSum Finset.univ fun i _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))
  exact (h.log fun x => (expSum_pos β x).ne').div_const β

theorem hasDerivAt_gaussianComparisonMaximum {x : ℝ → ι → ℝ} {t β : ℝ} {v : ι → ℝ}
    (hβ : β ≠ 0) (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => gaussianComparisonMaximum β (x s))
      (∑ j, gaussianComparisonWeight β (x t) j * v j) t := by
  apply (((hasDerivAt_expSum (β := β) hx).log (expSum_pos β (x t)).ne').div_const β).congr_deriv
  simp only [gaussianComparisonWeight, div_mul_eq_mul_div, ← Finset.sum_div]
  have hsum : ∑ j, Real.exp (β * x t j) * (β * v j) =
      β * ∑ j, Real.exp (β * x t j) * v j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  field_simp

theorem le_gaussianComparisonMaximum {β : ℝ} (hβ : 0 < β) (x : ι → ℝ) (i : ι) :
    x i ≤ gaussianComparisonMaximum β x := by
  have hexp : Real.exp (β * x i) ≤ expSum β x :=
    Finset.single_le_sum (fun j _ => Real.exp_nonneg (β * x j)) (Finset.mem_univ i)
  rw [gaussianComparisonMaximum, le_div_iff₀ hβ, mul_comm (x i) β, ← Real.log_exp (β * x i)]
  exact Real.strictMonoOn_log.monotoneOn (Real.exp_pos _) (expSum_pos β x) hexp

theorem gaussianComparisonMaximum_le {β a : ℝ} (hβ : 0 < β) {x : ι → ℝ}
    (ha : ∀ i, x i ≤ a) :
    gaussianComparisonMaximum β x ≤ a + Real.log (Fintype.card ι) / β := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hexp : expSum β x ≤ (Fintype.card ι : ℝ) * Real.exp (β * a) := by
    calc
      _ ≤ ∑ _ : ι, Real.exp (β * a) := Finset.sum_le_sum fun i _ =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ha i) hβ.le)
      _ = _ := by simp [nsmul_eq_mul]
  have hlog := Real.strictMonoOn_log.monotoneOn (expSum_pos β x)
    (mul_pos hc (Real.exp_pos _)) hexp
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
  rw [gaussianComparisonMaximum, div_le_iff₀ hβ]
  calc
    _ ≤ Real.log (Fintype.card ι) + β * a := hlog
    _ = _ := by field_simp; ring

omit [Nonempty ι] in
/-- Contraction of the soft maximum Hessian against a covariance matrix,
expressed through the variances of pairwise differences. -/
theorem gaussianComparison_covariance_contraction (w : ι → ℝ)
    (hw : ∑ i, w i = 1) (A : ι → ι → ℝ) :
    ∑ i, w i * (A i i - ∑ j, w j * A i j) =
      (∑ i, ∑ j, w i * w j * (A i i + A j j - 2 * A i j)) / 2 := by
  have h₁ (i : ι) : ∑ j, w i * w j * A i i = w i * A i i := by
    simp_rw [show ∀ j, w i * w j * A i i = w j * (w i * A i i) by intro j; ring]
    rw [← Finset.sum_mul, hw, one_mul]
  have h₂ : ∑ i, ∑ j, w i * w j * A j j = ∑ j, w j * A j j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [show ∀ i, w i * w j * A j j = w i * (w j * A j j) by intro i; ring]
    rw [← Finset.sum_mul, hw, one_mul]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁, h₂]
  have h₃ : ∑ i, ∑ j, w i * w j * (2 * A i j) = 2 * ∑ i, w i * ∑ j, w j * A i j := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h₃]
  ring

omit [Nonempty ι] in
theorem gaussianComparison_covariance_contraction_sym (w : ι → ℝ)
    (hw : ∑ i, w i = 1) (A : ι → ι → ℝ) :
    ∑ i, w i * (A i i - ∑ j, w j * A i j) =
      (∑ i, ∑ j, w i * w j * (A i i + A j j - A i j - A j i)) / 2 := by
  have hswap : ∑ i, ∑ j, w i * w j * A j i = ∑ i, ∑ j, w i * w j * A i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [gaussianComparison_covariance_contraction w hw A]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hswap]
  have htwo : ∑ i, ∑ j, w i * w j * (2 * A i j) =
      2 * ∑ i, ∑ j, w i * w j * A i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [htwo]
  ring

end ScalarPlusNuclear.Proofs
