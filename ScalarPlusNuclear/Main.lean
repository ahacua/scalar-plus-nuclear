import ScalarPlusNuclear.Basic

/-! Statements of the main results. A branch of the binary tree is a binary sequence. -/
namespace ScalarPlusNuclear

abbrev Branch := ℕ → Bool

/-- The data of a Banach space, with no countability or dimension assumptions. -/
structure Space (𝕜 : Type) [RCLike 𝕜] where
  carrier : Type
  [group : NormedAddCommGroup carrier]
  [normed : NormedSpace 𝕜 carrier]
  [complete : CompleteSpace carrier]

attribute [instance] Space.group Space.normed Space.complete

def MainProperties {𝕜 : Type} [RCLike 𝕜] (X : Space 𝕜) : Prop :=
  ¬ FiniteDimensional 𝕜 X.carrier ∧
  TopologicalSpace.SeparableSpace X.carrier ∧
  HasSchurProperty 𝕜 X.carrier ∧
  HasScalarPlusNuclearProperty 𝕜 X.carrier ∧
  HasCotypeTwo 𝕜 X.carrier ∧
  HasCotypeTwo 𝕜 (Dual 𝕜 X.carrier)

/-- Theorem 1.1, for the specified scalar field. -/
def Theorem11 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∃ X : Space 𝕜, MainProperties X

/-- Theorem 1.2. Both orders of each pair of distinct branches are quantified over. -/
def Theorem12 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∃ X : Branch → Space 𝕜, (∀ α, MainProperties (X α)) ∧
    ∀ α β, α ≠ β → ∀ T : (X α).carrier →L[𝕜] (X β).carrier, IsNuclear T

/-- The four assertions covered by Sections 7 and 8. -/
def MainResults : Prop :=
  (Theorem11 ℝ ∧ Theorem11 ℂ) ∧ (Theorem12 ℝ ∧ Theorem12 ℂ)

end ScalarPlusNuclear
