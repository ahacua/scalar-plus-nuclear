import ScalarPlusNuclear.Proofs.ApproximationProperty
import ScalarPlusNuclear.Proofs.SummingIdentity

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

theorem not_hasCompactApproximationProperty (hX : SectionNineHypotheses 𝕜 X) :
    ¬ HasCompactApproximationProperty 𝕜 X := by
  intro hCAP
  obtain ⟨C, hC, htrace⟩ := finiteRankTrace_norm_le_of_cap hX hCAP
  exact hX.1 (finiteDimensional_of_piTwoBound_identity hC (piTwoBound_identity_of_trace_bound hC.le htrace))

theorem proposition91 {𝕜 : Type} [RCLike 𝕜] : ScalarPlusNuclear.Proposition91 𝕜 := by
  intro X _ _ _ hX
  exact ⟨compact_approximable_nuclear hX, compactIsUniqueIdeal_of_sectionNine hX,
    scalarCharacter_nuclearBound hX, not_hasCompactApproximationProperty hX⟩

theorem proposition91Real : ScalarPlusNuclear.Proposition91 ℝ := proposition91

theorem proposition91Complex : ScalarPlusNuclear.Proposition91 ℂ := proposition91

end ScalarPlusNuclear.Proofs
