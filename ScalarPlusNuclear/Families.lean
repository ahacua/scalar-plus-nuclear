import ScalarPlusNuclear.Main
import ScalarPlusNuclear.Construction

/-! The tree construction and passage to complex scalars in Section 8.
These are intermediate formulations, separate from Theorems 1.1 and 1.2. -/

noncomputable section
namespace ScalarPlusNuclear

def CommonPrefix (α β : Branch) (n : ℕ) : Prop :=
  ∀ i : ℕ, i < n → α i = β i

/-- A quotient index belongs to a node and a position in that node's list of
steps. Two branches therefore use the same indices up to their separation. -/
def TreeIndices {r : ACRun} {X : Branch → Space ℝ}
    (c : ∀ α, Construction r (X α).carrier) : Prop :=
  ∀ α β : Branch, ∀ n i k m p q : ℕ, Scheduled n i k → Scheduled m p q →
    ((c α).idx n i k = (c β).idx m p q ↔
      n = m ∧ i = p ∧ k = q ∧ CommonPrefix α β n)

/-- The existence assertion for the family of real constructions.
The same finite-dimensional run is used for every branch. -/
def BranchConstructions : Prop :=
  ∃ (r : ACRun) (X : Branch → Space ℝ) (c : ∀ α, Construction r (X α).carrier),
    TreeIndices (X := X) c

def BetweenBranches : Prop :=
  ∀ (r : ACRun) (X : Branch → Space ℝ) (c : ∀ α, Construction r (X α).carrier),
    TreeIndices (X := X) c → ∀ α β, α ≠ β →
    ∀ T : (X α).carrier →L[ℝ] (X β).carrier,
      PiTwoBound T ((c α).K * ‖T‖) ∧ IsNuclear T

/-- The norm specified in the complex case of Section 8. -/
def complexificationNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : ℝ := ⨆ t : ℝ, ‖Real.cos t • x - Real.sin t • y‖

/-- The map j embeds the real space as the real part of Z.
Every z admits a unique representation j x + i j y. -/
structure Complexification (X : Space ℝ) (Z : Space ℂ) where
  j : X.carrier → Z.carrier
  add : ∀ x y, j (x + y) = j x + j y
  real_smul : ∀ (a : ℝ) x, j (a • x) = (a : ℂ) • j x
  coordinates : Function.Bijective
    (fun p : X.carrier × X.carrier => j p.1 + Complex.I • j p.2)
  norm_formula : ∀ x y, ‖j x + Complex.I • j y‖ = complexificationNorm x y

def ExistsComplexification : Prop :=
  ∀ X : Space ℝ, ∃ Z : Space ℂ, Nonempty (Complexification X Z)

/-- The real and imaginary parts of a complex operator on the real copy. -/
def RealAndImaginaryParts : Prop :=
  ∀ (X Y : Space ℝ) (Z W : Space ℂ) (a : Complexification X Z) (b : Complexification Y W)
    (T : Z.carrier →L[ℂ] W.carrier),
    ∃ U V : X.carrier →L[ℝ] Y.carrier, ∀ x,
      T (a.j x) = b.j (U x) + Complex.I • b.j (V x)

/-- The scalar extension of a nuclear operator is nuclear. -/
def NuclearComplexification : Prop :=
  ∀ (X Y : Space ℝ) (Z W : Space ℂ) (a : Complexification X Z) (b : Complexification Y W)
    (U : X.carrier →L[ℝ] Y.carrier), IsNuclear U →
    ∃ T : Z.carrier →L[ℂ] W.carrier, IsNuclear T ∧ ∀ x, T (a.j x) = b.j (U x)

def PassageToComplexScalars : Prop :=
  ∀ (X : Space ℝ) (Z : Space ℂ), Nonempty (Complexification X Z) →
    MainProperties X → MainProperties Z

/-- The pairwise non-isomorphism assertion following Theorem 1.2. -/
def PairwiseNonisomorphism (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ X : Branch → Space 𝕜, (∀ α, MainProperties (X α)) →
    (∀ α β, α ≠ β → ∀ T : (X α).carrier →L[𝕜] (X β).carrier, IsNuclear T) →
    ∀ α β, α ≠ β → IsEmpty ((X α).carrier ≃L[𝕜] (X β).carrier)

end ScalarPlusNuclear
