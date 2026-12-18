import ScalarPlusNuclear.Proofs.ContinuousTestMeasureCover
import ScalarPlusNuclear.Proofs.GaussianSupportPositivePart
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace ScalarPlusNuclear.Proofs

/-- Uniform expectation bounds for finite shifted supports control the whole
strict upper-tail event, with the gap between the thresholds in the denominator. -/
theorem measure_exists_inner_gt_le_of_integral_finiteSupportPositivePart
    {X Ω E : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (U : Set X) (A : X → E) (Z : Ω → E)
    (hA : Continuous A) (hZ : Measurable Z) (hZi : Integrable Z μ) {a c L : ℝ} (hac : a < c)
    (hInt : ∀ s : Finset X, (↑s : Set X) ⊆ U →
      (∫ ω, finiteSupportPositivePart (fun i : s => A i.val) a (Z ω) ∂μ) ≤ L) :
    MeasurableSet {ω | ∃ x ∈ U, c < ⟪A x, Z ω⟫_ℝ} ∧
    μ {ω | ∃ x ∈ U, c < ⟪A x, Z ω⟫_ℝ} ≤ ENNReal.ofReal (L / (c - a)) := by
  classical
  refine measure_exists_gt_le_of_finite μ U (fun ω x => ⟪A x, Z ω⟫_ℝ) c _
    (fun _ => hA.inner continuous_const) (fun x => (continuous_const.inner continuous_id).measurable.comp hZ) ?_
  intro s hs
  let Y (ω : Ω) := finiteSupportPositivePart (fun i : s => A i.val) a (Z ω)
  have hYi : Integrable Y μ := integrable_finiteSupportPositivePart hZi _ _
  have hY₀ : 0 ≤ᵐ[μ] Y := ae_of_all _ fun ω => finiteSupportPositivePart_nonneg _ _ _
  have hgap : 0 < c - a := sub_pos.mpr hac
  have hYmeas : AEMeasurable (fun ω => ENNReal.ofReal (Y ω)) μ := hYi.aemeasurable.ennreal_ofReal
  have hMarkov := meas_ge_le_lintegral_div hYmeas (ENNReal.ofReal_pos.mpr hgap).ne'
    ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal hYi hY₀] at hMarkov
  rw [ENNReal.ofReal_div_of_pos hgap]
  calc
    _ ≤ μ {ω | ENNReal.ofReal (c - a) ≤ ENNReal.ofReal (Y ω)} := by
      apply measure_mono
      rintro ω ⟨x, hx, hxc⟩
      exact ENNReal.ofReal_le_ofReal ((sub_le_sub_right hxc.le a).trans
        (inner_sub_le_finiteSupportPositivePart (fun i : s => A i.val) a (Z ω) ⟨x, hx⟩))
    _ ≤ ENNReal.ofReal (∫ ω, Y ω ∂μ) / ENNReal.ofReal (c - a) := hMarkov
    _ ≤ _ := ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (hInt s hs)) _

end ScalarPlusNuclear.Proofs
