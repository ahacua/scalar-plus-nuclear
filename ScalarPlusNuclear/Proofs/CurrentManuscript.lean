import ScalarPlusNuclear.Proofs.MainTheorems
import ScalarPlusNuclear.Proofs.CurrentIdeals
import ScalarPlusNuclear.Proofs.CurrentIdealCardinality
import ScalarPlusNuclear.Proofs.CurrentSharpPowers
import ScalarPlusNuclear.Proofs.CurrentCommutators
import ScalarPlusNuclear.Proofs.CurrentRepresentations
import ScalarPlusNuclear.Proofs.CurrentDecompositions
import ScalarPlusNuclear.Proofs.CurrentHUnitality

namespace ScalarPlusNuclear.Proofs

private theorem currentSectionFiveOver {𝕜 : Type} [RCLike 𝕜]
    (hComm : Current.Corollary59 𝕜) : Current.SectionFiveOver 𝕜 :=
  ⟨current_proposition51, currentProposition54, current_corollary55, currentCorollary56,
    currentCorollary57, currentProposition58, hComm⟩

theorem currentSectionFiveResults : Current.SectionFiveResults :=
  ⟨currentSectionFiveOver currentCorollary59Real,
    currentSectionFiveOver currentCorollary59Complex, lemma92, currentTheorem53⟩

theorem currentNumberedStatements : Current.NumberedStatements :=
  ⟨numberedStatements.1, numberedStatements.2.1, currentSectionFiveResults⟩

theorem currentFurtherAssertionsReal : Current.FurtherAssertions ℝ :=
  ⟨current_noDecompositions_of_noSchauderBasis noSchauderBasisReal, current_projectionBounds,
    currentProperSquaresReal, currentFailureOfHUnitalityReal, currentPointDerivationCorrespondence,
    currentCommutatorFacts⟩

theorem currentFurtherAssertionsComplex : Current.FurtherAssertions ℂ :=
  ⟨current_noDecompositions_of_noSchauderBasis noSchauderBasisComplex, current_projectionBounds,
    currentProperSquaresComplex, currentFailureOfHUnitalityComplex, currentPointDerivationCorrespondence,
    currentCommutatorFacts⟩

theorem currentManuscriptStatements : ScalarPlusNuclear.Current.ManuscriptStatements :=
  ⟨currentNumberedStatements, currentFurtherAssertionsReal, currentFurtherAssertionsComplex⟩

end ScalarPlusNuclear.Proofs
