import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace ScalarPlusNuclear.Proofs

/-- An invariant probability supported on a single orbit is the orbit law of
right-invariant Haar probability. Orbit representatives need no measurable choice. -/
theorem invariant_probability_eq_orbit_law {G X : Type*}
    [Group G] [MeasurableSpace G] [MeasurableSpace X] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsMulRightInvariant μ]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (act : G → X → X) (ha : Measurable (Function.uncurry act))
    (hact : ∀ g h x, act g (act h x) = act (g * h) x) (x₀ : X)
    (hν : ∀ g, ν.map (act g) = ν)
    (horbit : ∀ᵐ x ∂ν, ∃ g, act g x₀ = x) :
    ν = μ.map (fun g => act g x₀) := by
  ext s hs
  let χ : X → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hχ : Measurable χ := measurable_const.indicator hs
  have hbase : Measurable (fun g => act g x₀) := ha.of_uncurry_right
  have hIν (g : G) : (∫⁻ x, χ (act g x) ∂ν) = ∫⁻ x, χ x ∂ν := by
    rw [← lintegral_map hχ ha.of_uncurry_left, hν]
  have hIμ : ∀ᵐ x ∂ν, (∫⁻ g, χ (act g x) ∂μ) = ∫⁻ g, χ (act g x₀) ∂μ := by
    filter_upwards [horbit] with x hx
    obtain ⟨g₀, rfl⟩ := hx
    simp_rw [hact]
    let f : G → ℝ≥0∞ := fun g => χ (act g x₀)
    change (∫⁻ g, f (g * g₀) ∂μ) = ∫⁻ g, f g ∂μ
    have he := lintegral_map (μ := μ) (hχ.comp hbase) (measurable_mul_const g₀)
    rw [map_mul_right_eq_self μ g₀] at he
    exact he.symm
  calc
    ν s = ∫⁻ x, χ x ∂ν := by simp [χ, hs]
    _ = ∫⁻ g, ∫⁻ x, χ (act g x) ∂ν ∂μ := by simp only [hIν, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ g, χ (act g x) ∂μ ∂ν := lintegral_lintegral_swap (hχ.comp ha).aemeasurable
    _ = ∫⁻ g, χ (act g x₀) ∂μ := by
      rw [lintegral_congr_ae hIμ, lintegral_const, measure_univ, mul_one]
    _ = μ.map (fun g => act g x₀) s := by rw [← lintegral_map hχ hbase]; simp [χ, hs]

end ScalarPlusNuclear.Proofs
