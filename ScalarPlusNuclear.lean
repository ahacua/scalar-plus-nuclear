import ScalarPlusNuclear.Main
import ScalarPlusNuclear.Construction
import ScalarPlusNuclear.Families
import ScalarPlusNuclear.Consequences

/-!
# Banach spaces with the scalar-plus-nuclear property

The definitions below index the 17 numbered statements of the manuscript.
Each name denotes a proposition. The project supplies no proofs of these propositions.
-/
namespace ScalarPlusNuclear

/-- The ten numbered statements of Sections 2–7, all over the reals. -/
def IntermediateResults : Prop :=
  Lemma21 ∧ Lemma31 ∧ Lemma41 ∧ Lemma51 ∧ Corollary52 ∧ Lemma61 ∧
  Proposition62 ∧ Lemma71 ∧ Lemma72 ∧ Proposition73

/-- The Section 9 assertions which use the same formulation over either field. -/
def FieldConsequences (𝕜 : Type) [RCLike 𝕜] : Prop :=
  Proposition91 𝕜 ∧ Corollary94 𝕜 ∧ Proposition95 𝕜

/-- Lemma 9.2 is complex. Theorem 9.3 includes its own real and complex versions. -/
def SectionNineResults : Prop :=
  FieldConsequences ℝ ∧ FieldConsequences ℂ ∧ Lemma92 ∧ Theorem93

def NumberedStatements : Prop :=
  MainResults ∧ IntermediateResults ∧ SectionNineResults

end ScalarPlusNuclear
