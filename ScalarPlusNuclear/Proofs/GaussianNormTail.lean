import ScalarPlusNuclear.Proofs.GaussianSmallBall
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

private theorem gaussianPDFReal_exp_quarter (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (x ^ 2 / 4) =
      Real.sqrt 2 * gaussianPDFReal 0 2 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, NNReal.coe_ofNat, sub_zero, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  have he : -(x ^ 2) / 2 + x ^ 2 / 4 = -(x ^ 2) / (2 * 2) := by ring
  rw [he, ← mul_assoc, show 2 * Real.pi * 2 = 2 * (2 * Real.pi) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h₁ : Real.sqrt 2 ≠ 0 := by positivity
  have h₂ : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp
  rw [Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem gaussianReal_exp_quarter_integrable :
    Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun x => gaussianPDF_lt_top)]
  simp only [smul_eq_mul, toReal_gaussianPDF, gaussianPDFReal_exp_quarter]
  exact (integrable_gaussianPDFReal 0 2).const_mul _

private theorem gaussianReal_integral_exp_quarter :
    (∫ x : ℝ, Real.exp (x ^ 2 / 4) ∂gaussianReal 0 1) = Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp_rw [smul_eq_mul, gaussianPDFReal_exp_quarter, integral_const_mul,
    integral_gaussianPDFReal_eq_one 0 (by norm_num : (2 : NNReal) ≠ 0), mul_one]

private theorem stdGaussian_exp_quarter {n : ℕ} :
    Integrable (fun g : Hilb ℝ n => Real.exp (‖g‖ ^ 2 / 4))
        (stdGaussian (Hilb ℝ n)) ∧
      (∫ g : Hilb ℝ n, Real.exp (‖g‖ ^ 2 / 4) ∂stdGaussian (Hilb ℝ n)) =
        (Real.sqrt 2) ^ n := by
  classical
  let g : (Fin n → ℝ) → Hilb ℝ n := WithLp.toLp 2
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let f (z : Hilb ℝ n) := Real.exp (‖z‖ ^ 2 / 4)
  have hfg (x : Fin n → ℝ) : f (g x) = ∏ i : Fin n, Real.exp (x i ^ 2 / 4) := by
    rw [show f (g x) = Real.exp (‖g x‖ ^ 2 / 4) from rfl, EuclideanSpace.real_norm_sq_eq,
      Finset.sum_div, Real.exp_sum]
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hmap : μ.map g = stdGaussian (Hilb ℝ n) := map_pi_eq_stdGaussian
  constructor
  · change Integrable f (stdGaussian (Hilb ℝ n))
    rw [← hmap, integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable]
    change Integrable (fun x => f (g x)) μ
    simp_rw [hfg]
    exact Integrable.fintype_prod (fun _ : Fin n => gaussianReal_exp_quarter_integrable)
  · change (∫ z, f z ∂stdGaussian (Hilb ℝ n)) = _
    rw [← hmap, integral_map hg.aemeasurable hf.aestronglyMeasurable]
    simp_rw [hfg]
    change (∫ x : Fin n → ℝ, ∏ i : Fin n, Real.exp (x i ^ 2 / 4)
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = _
    rw [integral_fintype_prod_eq_pow (ι := Fin n) (μ := gaussianReal 0 1)
      (fun x : ℝ => Real.exp (x ^ 2 / 4)), Fintype.card_fin, gaussianReal_integral_exp_quarter]

/-- An exponential upper tail for the Euclidean norm of a standard Gaussian vector. -/
theorem stdGaussian_norm_upper_tail (n : ℕ) :
    stdGaussian (Hilb ℝ n) {g | 6 * Real.sqrt n < ‖g‖} ≤ ENNReal.ofReal ((1 / 256 : ℝ) ^ n) := by
  let μ := stdGaussian (Hilb ℝ n)
  let f (g : Hilb ℝ n) := Real.exp (‖g‖ ^ 2 / 4)
  let A : Set (Hilb ℝ n) := {g | 6 * Real.sqrt n < ‖g‖}
  have hf0 : 0 ≤ᵐ[μ] f := ae_of_all _ fun _ => Real.exp_nonneg _
  have hA : A ⊆ {g | Real.exp (9 * n) ≤ f g} := by
    intro g hg
    change 6 * Real.sqrt n < ‖g‖ at hg
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ 6 * Real.sqrt (n : ℝ)) (norm_nonneg g)).2 hg.le
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hs
    apply Real.exp_le_exp.mpr
    linarith
  have hmeas : μ.real A ≤ μ.real {g | Real.exp (9 * n) ≤ f g} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hA)
  have hmark := mul_meas_ge_le_integral_of_nonneg hf0 (stdGaussian_exp_quarter (n := n)).1
    (Real.exp (9 * n))
  have hprob : μ.real A ≤ (Real.sqrt 2 / Real.exp 9) ^ n := by
    apply (mul_le_mul_iff_of_pos_left (Real.exp_pos (9 * n))).mp
    calc
      _ ≤ ∫ g, f g ∂μ := (mul_le_mul_of_nonneg_left hmeas (Real.exp_nonneg _)).trans hmark
      _ = (Real.sqrt 2) ^ n := (stdGaussian_exp_quarter (n := n)).2
      _ = _ := by
        rw [mul_comm (9 : ℝ), Real.exp_nat_mul, ← mul_pow]
        congr 1
        field_simp
  have hexp : (512 : ℝ) ≤ Real.exp 9 := by
    rw [show (9 : ℝ) = (9 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    simpa only [show (2 : ℝ) ^ (9 : ℕ) = 512 by norm_num] using
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 9)
  have hbase : Real.sqrt 2 / Real.exp 9 ≤ (1 / 256 : ℝ) := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith [show Real.sqrt 2 ≤ (2 : ℝ) from Real.sqrt_le_iff.mpr (by norm_num)]
  change μ A ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  exact ENNReal.ofReal_le_ofReal (hprob.trans (pow_le_pow_left₀ (by positivity) hbase n))

end ScalarPlusNuclear.Proofs
