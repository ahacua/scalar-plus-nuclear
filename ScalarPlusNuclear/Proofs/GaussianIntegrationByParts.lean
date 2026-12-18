import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section

open MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

private theorem hasDerivAt_standardGaussianDensity (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x * gaussianPDFReal 0 1 x)) x := by
  have h : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
    convert ((hasDerivAt_id x).pow 2).neg.div_const 2 using 1
    · rfl
    · change -x = -(↑(2 : ℕ) * x ^ (2 - 1 : ℕ) * 1) / 2
      norm_num
      ring
  rw [show gaussianPDFReal 0 1 = fun y =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) by
    funext y
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]]
  exact (h.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹)).congr_deriv (by ring)

private theorem integrable_standardGaussianDensity_mul_id :
    Integrable (fun x => x * gaussianPDFReal 0 1 x) := by
  convert (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹) using 1
  ext x
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [show -(x ^ 2) / (2 : ℝ) = -(1 / 2) * x ^ 2 by ring]
  ring

/-- Integration by parts for the standard one-dimensional Gaussian measure. -/
theorem gaussianReal_integral_mul_eq_integral_deriv {f f' : ℝ → ℝ} {C C' : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h'f : Measurable f')
    (hC : ∀ x, ‖f x‖ ≤ C) (hC' : ∀ x, ‖f' x‖ ≤ C') :
    (∫ x, x * f x ∂gaussianReal 0 1) = ∫ x, f' x ∂gaussianReal 0 1 := by
  let g := gaussianPDFReal 0 1
  have hgm : Integrable g := integrable_gaussianPDFReal _ _
  have hmeas : AEStronglyMeasurable f volume :=
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).aestronglyMeasurable
  have hfg : Integrable (f * g) := hgm.bdd_mul hmeas (ae_of_all _ hC)
  have hf'g : Integrable (f' * g) := hgm.bdd_mul h'f.aestronglyMeasurable (ae_of_all _ hC')
  have hfg' : Integrable (f * (fun x => -(x * g x))) :=
    integrable_standardGaussianDensity_mul_id.neg.bdd_mul hmeas (ae_of_all _ hC)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (v := g) (u' := f') (v' := fun x => -(x * g x))
    (fun x _ => hf x) (fun x _ => hasDerivAt_standardGaussianDensity x) hfg' hf'g hfg
  have heq (x : ℝ) : f x * -(x * g x) = -(g x * (x * f x)) := by ring
  simp_rw [heq, integral_neg, neg_inj] at h
  simp only [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
  change (∫ x, g x * (x * f x)) = ∫ x, g x * f' x
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

/-- Coordinate integration by parts for a finite product of standard Gaussian
measures. The hypotheses bound the function and its coordinate derivative. -/
theorem gaussianPi_integral_coordinate_mul_eq_integral_deriv {n : ℕ} (i : Fin (n + 1))
    {f f' : (Fin (n + 1) → ℝ) → ℝ} {C C' : ℝ}
    (hf : Measurable f) (hf' : Measurable f')
    (hC : ∀ z, ‖f z‖ ≤ C) (hC' : ∀ z, ‖f' z‖ ≤ C')
    (hD : ∀ z x, HasDerivAt (fun s => f (i.insertNth s z)) (f' (i.insertNth x z)) x) :
    (∫ x, x i * f x ∂Measure.pi (fun _ => gaussianReal 0 1)) =
      ∫ x, f' x ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  let ν := gaussianReal 0 1
  let μ := Measure.pi (fun _ : Fin n => ν)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have he : MeasurePreserving e (ν.prod μ) (Measure.pi (fun _ => ν)) :=
    (measurePreserving_piFinSuccAbove (fun _ => ν) i).symm _
  rw [← he.integral_comp' (fun x => x i * f x), ← he.integral_comp' f']
  have heval (p : ℝ × (Fin n → ℝ)) : e p = i.insertNth p.1 p.2 := rfl
  change (∫ p, (e p) i * f (e p) ∂ν.prod μ) = ∫ p, f' (e p) ∂ν.prod μ
  simp only [heval, Fin.insertNth_apply_same]
  have hi : Integrable (fun x : ℝ => x) ν := (memLp_one_iff_integrable.mp
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1))
  have hleft : Integrable (fun p : ℝ × (Fin n → ℝ) => p.1 * f (i.insertNth p.1 p.2)) (ν.prod μ) := by
    simpa only [Function.comp_apply, heval] using (hi.comp_fst μ).mul_bdd
      ((hf.comp e.measurable).aestronglyMeasurable) (ae_of_all _ fun p => hC (e p))
  have hright : Integrable (fun p : ℝ × (Fin n → ℝ) => f' (i.insertNth p.1 p.2)) (ν.prod μ) := by
    simpa only [Function.comp_def, heval] using ((integrable_const (μ := ν.prod μ) C').mono'
      ((hf'.comp e.measurable).aestronglyMeasurable) (ae_of_all _ fun p => hC' (e p)))
  rw [integral_prod_symm _ hleft, integral_prod_symm _ hright]
  apply integral_congr_ae
  refine ae_of_all _ fun z => gaussianReal_integral_mul_eq_integral_deriv (hD z) ?_
    (fun x => hC (i.insertNth x z)) (fun x => hC' (i.insertNth x z))
  exact hf'.comp (e.measurable.comp (measurable_id.prodMk measurable_const))

end ScalarPlusNuclear.Proofs
