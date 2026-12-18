import ScalarPlusNuclear.Proofs.ComplexificationSpectrum
import ScalarPlusNuclear.Proofs.CompactOperators

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

theorem compactPower_le_nuclearPower (hX : SectionNineHypotheses 𝕜 X) (r : ℕ) :
    CompactPower 𝕜 X r ≤ AlgebraicPower IsNuclear r := by
  apply Submodule.span_le.mpr
  rintro T ⟨L, hlen, hall, hprod⟩
  exact Submodule.subset_span ⟨L, hlen, fun A hA => isCompactOperator_isNuclear hX (hall A hA), hprod⟩

theorem eigenvaluesInLp_of_mem_compactPower (h92 : ScalarPlusNuclear.Lemma92) {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (hY : SectionNineHypotheses ℂ Y)
    {r : ℕ} (hr : 0 < r) {T : Operators ℂ Y} (hT : T ∈ CompactPower ℂ Y r) :
    EigenvaluesInLp T.toLinearMap (2 / (r : ℝ)) :=
  h92 Y r hr T (compactPower_le_nuclearPower hY r hT)

theorem realEigenvaluesInLp_of_mem_compactPower (h92 : ScalarPlusNuclear.Lemma92) {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (hY : SectionNineHypotheses ℝ Y)
    {r : ℕ} (hr : 0 < r) {T : Operators ℝ Y} (hT : T ∈ CompactPower ℝ Y r) :
    RealEigenvaluesInLp T (2 / (r : ℝ)) := by
  let Z : Space ℝ := ⟨Y⟩
  exact realEigenvaluesInLp_of_lemma92 h92 (X := Z) r hr (U := T) (compactPower_le_nuclearPower hY r hT)

end ScalarPlusNuclear.Proofs
