import ScalarPlusNuclear.Families
import ScalarPlusNuclear.Proofs.Nuclear

namespace ScalarPlusNuclear.Proofs

private theorem pairwiseNonisomorphism (𝕜 : Type) [RCLike 𝕜] :
    ScalarPlusNuclear.PairwiseNonisomorphism 𝕜 := by
  intro X hX hT α β hne
  refine ⟨fun e => (hX α).1 ?_⟩
  have he : IsCompactOperator e.toContinuousLinearMap :=
    isNuclear_isCompactOperator (hT α β hne e.toContinuousLinearMap)
  have hcomp : (⇑e.symm.toContinuousLinearMap ∘ ⇑e.toContinuousLinearMap) = _root_.id := by
    funext x
    exact e.symm_apply_apply x
  have hid : IsCompactOperator (_root_.id : (X α).carrier → (X α).carrier) :=
    hcomp ▸ he.clm_comp e.symm.toContinuousLinearMap
  exact FiniteDimensional.of_isCompactOperator_id hid

theorem pairwiseNonisomorphismReal : ScalarPlusNuclear.PairwiseNonisomorphism ℝ :=
  pairwiseNonisomorphism ℝ

theorem pairwiseNonisomorphismComplex : ScalarPlusNuclear.PairwiseNonisomorphism ℂ :=
  pairwiseNonisomorphism ℂ

end ScalarPlusNuclear.Proofs
