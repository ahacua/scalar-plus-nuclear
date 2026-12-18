import ScalarPlusNuclear.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Multivariate

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

private def laplaceEnvelope (t x : ℝ) : ℝ := Real.exp (-(t⁻¹) * |x|)

private theorem integral_laplaceEnvelope {t : ℝ} (ht : 0 < t) :
    Integrable (laplaceEnvelope t) ∧ (∫ x : ℝ, laplaceEnvelope t x) = 2 * t := by
  have hp : 0 < t⁻¹ := inv_pos.mpr ht
  have hneg : -(t⁻¹) < 0 := neg_lt_zero.mpr hp
  have hleft : EqOn (fun x : ℝ => Real.exp (t⁻¹ * x)) (laplaceEnvelope t) (Iic 0) := by
    intro x hx
    simp [laplaceEnvelope, abs_of_nonpos (mem_Iic.mp hx)]
  have hright : EqOn (fun x : ℝ => Real.exp (-(t⁻¹) * x)) (laplaceEnvelope t) (Ioi 0) := by
    intro x hx
    simp [laplaceEnvelope, abs_of_pos (mem_Ioi.mp hx)]
  have hl := (integrableOn_exp_mul_Iic hp 0).congr_fun hleft measurableSet_Iic
  have hr := (integrableOn_exp_mul_Ioi hneg 0).congr_fun hright measurableSet_Ioi
  have hint : Integrable (laplaceEnvelope t) := by
    have hu : (Iic (0 : ℝ) ∪ Ioi 0 : Set ℝ) = univ := by
      ext x
      simpa only [mem_union, mem_Iic, mem_Ioi, mem_univ, iff_true] using le_or_gt x 0
    exact integrableOn_univ.mp (hu ▸ integrableOn_union.mpr ⟨hl,hr⟩)
  refine ⟨hint, ?_⟩
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hint, compl_Ioi]
  rw [setIntegral_congr_fun measurableSet_Ioi hright.symm,
    setIntegral_congr_fun measurableSet_Iic hleft.symm, integral_exp_mul_Ioi hneg,
    integral_exp_mul_Iic hp]
  simp [two_mul]

private theorem gaussianPDFReal_standard_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (2 * Real.pi) := Real.le_sqrt_of_sq_le (by nlinarith [Real.two_le_pi])
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := (inv_le_one₀ (zero_lt_one.trans_le hs)).mpr hs
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num))
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  exact (mul_le_mul hinv hexp (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The negative absolute-value Laplace transform of a standard normal
is bounded by that of Lebesgue measure, since its density is at most one. -/
theorem integral_gaussianReal_exp_neg_abs_div_le {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, Real.exp (-|x| / t) ∂gaussianReal 0 1) ≤ 2 * t := by
  have hfun : (fun x : ℝ => Real.exp (-|x| / t)) = laplaceEnvelope t := by
    funext x
    simp [laplaceEnvelope, div_eq_inv_mul]
  rw [hfun, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0),
    ← (integral_laplaceEnvelope ht).2]
  refine integral_mono_of_nonneg ?_ (integral_laplaceEnvelope ht).1 ?_
  · exact ae_of_all _ fun x => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_nonneg _)
  · exact ae_of_all _ fun x => mul_le_of_le_one_left (Real.exp_nonneg _) (gaussianPDFReal_standard_le_one x)

private theorem stdGaussian_integral_exp_neg_sum_abs {n : ℕ} {t : ℝ} (ht : 0 < t) :
    (∫ g : Hilb ℝ n, Real.exp (-(t⁻¹) * ∑ i, |g i|) ∂stdGaussian (Hilb ℝ n)) ≤ (2 * t) ^ n := by
  classical
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  change (∫ g : Fin n → ℝ, Real.exp (-(t⁻¹) * ∑ i, |g i|)
    ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≤ _
  simp only [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (ι := Fin n) (μ := gaussianReal 0 1)
      (fun x : ℝ => Real.exp (-(t⁻¹) * |x|)), Fintype.card_fin]
  apply pow_le_pow_left₀ (integral_nonneg fun _ => Real.exp_nonneg _) _ n
  simpa [div_eq_inv_mul] using integral_gaussianReal_exp_neg_abs_div_le ht

/-- The standard Gaussian measure of the scaled ℓ¹ ball in `ℝⁿ` is at most
`(6 * t) ^ n`. The bound uses normalized coordinate magnitude `t`. -/
theorem stdGaussian_sum_abs_small_ball (n : ℕ) {t : ℝ} (ht : 0 < t) :
    stdGaussian (Hilb ℝ n) {g | ∑ i, |g i| ≤ (n : ℝ) * t} ≤ ENNReal.ofReal ((6 * t) ^ n) := by
  classical
  let μ := stdGaussian (Hilb ℝ n)
  let f (g : Hilb ℝ n) : ℝ := Real.exp (-(t⁻¹) * ∑ i, |g i|)
  let A : Set (Hilb ℝ n) := {g | ∑ i, |g i| ≤ (n : ℝ) * t}
  have hf0 : 0 ≤ᵐ[μ] f := ae_of_all _ fun _ => Real.exp_nonneg _
  have hfint : Integrable f μ := by
    have hc : Continuous f := by dsimp [f]; fun_prop
    exact (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (inv_nonneg.mpr ht.le)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hA : A ⊆ {g | Real.exp (-(n : ℝ)) ≤ f g} := by
    intro g hg
    change ∑ i, |g i| ≤ (n : ℝ) * t at hg
    apply Real.exp_le_exp.mpr
    calc
      -(n : ℝ) = -(t⁻¹) * ((n : ℝ) * t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr (inv_nonneg.mpr ht.le))
  have hmeas : μ.real A ≤ μ.real {g | Real.exp (-(n : ℝ)) ≤ f g} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hA)
  have hmark := mul_meas_ge_le_integral_of_nonneg hf0 hfint (Real.exp (-(n : ℝ)))
  have hexp : Real.exp (-(n : ℝ)) = (Real.exp 1)⁻¹ ^ n := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul, mul_neg, mul_one]
  have hprob : μ.real A ≤ (2 * Real.exp 1 * t) ^ n := by
    apply (mul_le_mul_iff_of_pos_left (Real.exp_pos (-(n : ℝ)))).mp
    calc
      _ ≤ ∫ g, f g ∂μ := (mul_le_mul_of_nonneg_left hmeas (Real.exp_nonneg _)).trans hmark
      _ ≤ (2 * t) ^ n := stdGaussian_integral_exp_neg_sum_abs ht
      _ = _ := by
        rw [hexp, ← mul_pow]
        congr 1
        field_simp
  change μ A ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  apply ENNReal.ofReal_le_ofReal
  refine hprob.trans (pow_le_pow_left₀ (by positivity) ?_ n)
  have hb : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht.le]

theorem stdGaussian_mean_abs_small_ball {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    stdGaussian (Hilb ℝ n) {g | (𝔼 i : Fin n, |g i|) ≤ t} ≤ ENNReal.ofReal ((6 * t) ^ n) := by
  have h : {g : Hilb ℝ n | (𝔼 i : Fin n, |g i|) ≤ t} = {g | ∑ i, |g i| ≤ (n : ℝ) * t} := by
    ext g
    simp only [mem_ofPred_eq, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n), mul_comm t (n : ℝ)]
  rw [h]
  exact stdGaussian_sum_abs_small_ball n ht

end ScalarPlusNuclear.Proofs
