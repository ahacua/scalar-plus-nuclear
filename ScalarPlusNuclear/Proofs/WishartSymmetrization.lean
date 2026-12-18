import ScalarPlusNuclear.Proofs.GaussianWishartMoments
import ScalarPlusNuclear.Proofs.GaussianSupportPositivePart

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace ScalarPlusNuclear.Proofs

theorem integrable_polarizedWishart_finiteSupportPositivePart {ι : Type} [Fintype ι]
    {n k : ℕ} (A : ι → EuclideanMatrix n n) (a : ℝ) :
    let μ := stdGaussian (EuclideanMatrix n k)
    Integrable (fun p : EuclideanMatrix n k × EuclideanMatrix n k =>
      finiteSupportPositivePart A a (frobeniusEncode (frobeniusDecode p.1 * (frobeniusDecode p.2)ᵀ +
        frobeniusDecode p.2 * (frobeniusDecode p.1)ᵀ))) (μ.prod μ) := by
  intro μ
  let R : (EuclideanMatrix n k × EuclideanMatrix n k) →L[ℝ]
      (EuclideanMatrix n k × EuclideanMatrix n k) := ContinuousLinearMap.rotation (Real.pi / 4)
  have hm : MeasurePreserving R (μ.prod μ) (μ.prod μ) :=
    ⟨R.continuous.measurable, IsGaussian.map_rotation_eq_self integral_id_stdGaussian _⟩
  have hW : Integrable gaussianWishart μ := integrable_gaussianWishart
  have hf := integrable_finiteSupportPositivePart ((hW.comp_fst μ).sub (hW.comp_snd μ)) A a
  have he (p : EuclideanMatrix n k × EuclideanMatrix n k) :
      gaussianWishart (R p).1 - gaussianWishart (R p).2 =
        frobeniusEncode (frobeniusDecode p.1 * (frobeniusDecode p.2)ᵀ +
          frobeniusDecode p.2 * (frobeniusDecode p.1)ᵀ) := by
    dsimp only [gaussianWishart, R]
    rw [← frobeniusEncode_sub, wishart_diff_rotation]
  refine (hm.integrable_comp_of_integrable hf).congr (ae_of_all _ fun p => ?_)
  exact congrArg (finiteSupportPositivePart A a) (he p)

/-- Jensen symmetrization of a centered Wishart matrix, followed by the
Gaussian rotation which turns a difference of squares into a bilinear form. -/
theorem integral_gaussianWishart_finiteSupportPositivePart_le_polarized
    {ι : Type} [Fintype ι] {n k : ℕ} (A : ι → EuclideanMatrix n n) (a : ℝ) :
    let C := frobeniusEncode ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
    let μ := stdGaussian (EuclideanMatrix n k)
    (∫ G, finiteSupportPositivePart A a (gaussianWishart G - C) ∂μ) ≤
      ∫ H, ∫ G, finiteSupportPositivePart A a
        (frobeniusEncode (frobeniusDecode G * (frobeniusDecode H)ᵀ +
          frobeniusDecode H * (frobeniusDecode G)ᵀ)) ∂μ ∂μ := by
  intro C μ
  let Φ := finiteSupportPositivePart A a
  let f (p : EuclideanMatrix n k × EuclideanMatrix n k) :=
    Φ (gaussianWishart p.1 - gaussianWishart p.2)
  have hW : Integrable gaussianWishart μ := integrable_gaussianWishart
  have hf : Integrable f (μ.prod μ) :=
    integrable_finiteSupportPositivePart ((hW.comp_fst μ).sub (hW.comp_snd μ)) A a
  have hcont : Continuous f := (continuous_finiteSupportPositivePart A a).comp
    ((continuous_gaussianWishart.comp continuous_fst).sub
      (continuous_gaussianWishart.comp continuous_snd))
  have hle (G : EuclideanMatrix n k) : Φ (gaussianWishart G - C) ≤
      ∫ H, Φ (gaussianWishart G - gaussianWishart H) ∂μ := by
    have hi : Integrable (fun H => gaussianWishart G - gaussianWishart H) μ :=
      (integrable_const _).sub hW
    have hJ := (convexOn_finiteSupportPositivePart A a).map_integral_le
      (continuous_finiteSupportPositivePart A a).continuousOn isClosed_univ
      (ae_of_all μ fun _ => Set.mem_univ _) hi (integrable_finiteSupportPositivePart hi A a)
    rwa [integral_sub (integrable_const _) hW, integral_const, probReal_univ, one_smul,
      integral_gaussianWishart] at hJ
  let R : (EuclideanMatrix n k × EuclideanMatrix n k) →L[ℝ]
      (EuclideanMatrix n k × EuclideanMatrix n k) := ContinuousLinearMap.rotation (Real.pi / 4)
  have hm : MeasurePreserving R (μ.prod μ) (μ.prod μ) :=
    ⟨R.continuous.measurable, IsGaussian.map_rotation_eq_self integral_id_stdGaussian _⟩
  have he (x : EuclideanMatrix n k × EuclideanMatrix n k) :
      f (R x) = Φ (frobeniusEncode (frobeniusDecode x.1 * (frobeniusDecode x.2)ᵀ +
        frobeniusDecode x.2 * (frobeniusDecode x.1)ᵀ)) := by
    dsimp only [f, gaussianWishart, R]
    rw [← frobeniusEncode_sub, wishart_diff_rotation]
  calc
    _ ≤ ∫ G, ∫ H, Φ (gaussianWishart G - gaussianWishart H) ∂μ ∂μ :=
      integral_mono (integrable_finiteSupportPositivePart (hW.sub (integrable_const C)) A a)
        hf.integral_prod_left hle
    _ = ∫ p, f p ∂μ.prod μ := (integral_prod _ hf).symm
    _ = ∫ p, f (R p) ∂μ.prod μ := by
      rw [← integral_map R.continuous.measurable.aemeasurable hcont.aestronglyMeasurable, hm.map_eq]
    _ = _ := by
      change (∫ p, (f ∘ R) p ∂μ.prod μ) = _
      rw [integral_prod_symm _ (hm.integrable_comp_of_integrable hf)]
      simp_rw [Function.comp_apply, he, Φ]

end ScalarPlusNuclear.Proofs
