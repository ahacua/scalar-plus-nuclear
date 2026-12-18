import ScalarPlusNuclear
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Banach spaces with the scalar-plus-nuclear property

Statement index for the 21 numbered results of scalar_plus_nuclear_v6.tex.
The older index and its declarations remain available to the existing proofs.
This module imports the statement files only. All targets have type Prop.
-/

noncomputable section
open Filter Topology

namespace ScalarPlusNuclear.Current

/-! ## Sections 1–4

The numbered results have the original content. Section 4 proves Theorem 1.2.
The old construction labels are retained in the right-hand column below.
-/

abbrev Theorem11 := ScalarPlusNuclear.Theorem11
abbrev Theorem12 := ScalarPlusNuclear.Theorem12
abbrev Lemma21 := ScalarPlusNuclear.Lemma21
abbrev Lemma31 := ScalarPlusNuclear.Lemma31
abbrev Lemma32 := ScalarPlusNuclear.Lemma41
abbrev Lemma33 := ScalarPlusNuclear.Lemma51
abbrev Corollary34 := ScalarPlusNuclear.Corollary52
abbrev Lemma35 := ScalarPlusNuclear.Lemma61
abbrev Proposition36 := ScalarPlusNuclear.Proposition62
abbrev Lemma37 := ScalarPlusNuclear.Lemma71
abbrev Lemma38 := ScalarPlusNuclear.Lemma72
abbrev Proposition39 := ScalarPlusNuclear.Proposition73

/-! ## Section 5. Definitions -/

/-- Completeness is supplied at each use. No features of the construction are assumed. -/
def SectionFiveHypotheses (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  TopologicalSpace.SeparableSpace X ∧ SectionNineHypotheses 𝕜 X

section Definitions
variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A linear subspace invariant under both multiplications, with no closure condition. -/
def IsTwoSidedIdeal (I : Submodule 𝕜 (Operators 𝕜 E)) : Prop :=
  ∀ A B : Operators 𝕜 E, B ∈ I → A * B ∈ I ∧ B * A ∈ I

/-- The strict interval between the finite-rank and approximable operators. -/
def InIdealInterval (I : Submodule 𝕜 (Operators 𝕜 E)) : Prop :=
  IsTwoSidedIdeal I ∧
  {T : Operators 𝕜 E | IsFiniteRank T} ⊂ (I : Set (Operators 𝕜 E)) ∧
  (I : Set (Operators 𝕜 E)) ⊂ {T : Operators 𝕜 E | IsApproximable T}

/-- Finite linear combinations of ordered products. No norm closure is taken. -/
def NuclearPower (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (r : ℕ) : Submodule 𝕜 (Operators 𝕜 E) :=
  AlgebraicPower IsNuclear r

/-- Both infinitude and pairwise finite intersections are part of the convention
in Section 5. A family on a sparse subset of ℕ can be viewed as a family on ℕ. -/
def IsAlmostDisjointFamily (M : Set (Set ℕ)) : Prop :=
  (∀ s ∈ M, s.Infinite) ∧ M.Pairwise (fun s t => (s ∩ t).Finite)

/-- The linear span of all commutators of bounded endomorphisms. -/
def CommutatorSpan (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Submodule 𝕜 (Operators 𝕜 E) :=
  Submodule.span 𝕜 {T | ∃ U V : Operators 𝕜 E, T = U * V - V * U}

/-- Precisely the matrices with entries (a,b) in the first row and (0,a) in the second. -/
def DualNumberMatrices (𝕜 : Type) [RCLike 𝕜] : Set (Matrix (Fin 2) (Fin 2) 𝕜) :=
  {M | M 1 0 = 0 ∧ M 0 0 = M 1 1}

end Definitions

/-! ## 5.1. Closed ideals and approximation -/

/-- Proposition 5.1 includes the closure of every nonzero proper algebraic ideal. -/
def Proposition51 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionFiveHypotheses 𝕜 X →
    (∀ T : Operators 𝕜 X, (IsApproximable T ↔ IsCompactOperator T) ∧
      (IsCompactOperator T ↔ IsNuclear T)) ∧
    (∀ I : Submodule 𝕜 (Operators 𝕜 X), IsTwoSidedIdeal I → I ≠ ⊥ → I ≠ ⊤ →
      closure (I : Set (Operators 𝕜 X)) = {T | IsNuclear T}) ∧
    (∃ I : Submodule 𝕜 (Operators 𝕜 X), NontrivialClosedIdeal I ∧
      (∀ T : Operators 𝕜 X, T ∈ I ↔ IsNuclear T) ∧
      ∀ J : Submodule 𝕜 (Operators 𝕜 X), NontrivialClosedIdeal J → J = I) ∧
    (∃ χ : Operators 𝕜 X →ₐ[𝕜] 𝕜, IsScalarCharacter χ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ T : Operators 𝕜 X,
        NuclearBound (T - χ T • ContinuousLinearMap.id 𝕜 X) (C * ‖T‖)) ∧
    ¬ HasCompactApproximationProperty 𝕜 X

/-! ## 5.2. Eigenvalues and algebraic powers -/

/-- Lemma 5.2 applies to every complex Banach space. -/
abbrev Lemma52 := ScalarPlusNuclear.Lemma92

/-- Theorem 5.3 over a specified field. The single witness is chosen before r and p.
The inclusion is explicit because QuotientDimension uses the intersection in general. -/
def PowerConclusion {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (inLp : Operators 𝕜 X → ℝ → Prop) : Prop :=
  (∀ r : ℕ, 0 < r →
    NuclearPower 𝕜 X (r + 1) ≤ NuclearPower 𝕜 X r ∧
    QuotientDimension (NuclearPower 𝕜 X r) (NuclearPower 𝕜 X (r + 1)) =
      Cardinal.continuum) ∧
  ∃ S : Operators 𝕜 X, IsNuclear S ∧ ∀ r : ℕ, 0 < r →
    (∀ p : ℝ, 0 < p → p < 2 / (r : ℝ) → ¬ inLp (S ^ r) p) ∧
    S ^ r ∈ NuclearPower 𝕜 X r ∧ S ^ r ∉ NuclearPower 𝕜 X (r + 1)

def Theorem53Real : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    SectionFiveHypotheses ℝ X →
    PowerConclusion (𝕜 := ℝ) (X := X) RealEigenvaluesInLp

def Theorem53Complex : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
    SectionFiveHypotheses ℂ X →
    PowerConclusion (𝕜 := ℂ) (X := X) (fun T => EigenvaluesInLp T.toLinearMap)

def Theorem53 : Prop := Theorem53Real ∧ Theorem53Complex

/-! ## 5.3. Algebraic ideals -/

/-- Proposition 5.4 is independent of the scalar-plus-nuclear property.
Both cardinalities count ideals as subspaces, not generating families. -/
def Proposition54 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E], ¬ FiniteDimensional 𝕜 E →
    Cardinal.mk {I : Submodule 𝕜 (Operators 𝕜 E) // IsTwoSidedIdeal I} =
      2 ^ Cardinal.continuum ∧
    Cardinal.mk {I : Submodule 𝕜 (Operators 𝕜 E) // InIdealInterval I} =
      2 ^ Cardinal.continuum ∧
    ∀ I : Submodule 𝕜 (Operators 𝕜 E), InIdealInterval I →
      ¬ IsClosed (I : Set (Operators 𝕜 E)) ∧
      closure (I : Set (Operators 𝕜 E)) = {T | IsApproximable T}

/-- Both endpoints are allowed. There is no closedness or cardinality condition. -/
def Corollary55 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionFiveHypotheses 𝕜 X → ∀ r : ℕ, 0 < r →
    ∀ I : Submodule 𝕜 (Operators 𝕜 X),
      NuclearPower 𝕜 X (r + 1) ≤ I → I ≤ NuclearPower 𝕜 X r → IsTwoSidedIdeal I

/-! ## 5.4. Point derivations and finite-dimensional representations -/

/-- Corollary 5.6. The universal assertion concerns every nonzero point derivation. -/
def Corollary56 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionFiveHypotheses 𝕜 X →
    ∃ χ : Operators 𝕜 X →ₐ[𝕜] 𝕜, IsScalarCharacter χ ∧
      (∃ D : Operators 𝕜 X →ₗ[𝕜] 𝕜, IsPointDerivation χ D ∧ D ≠ 0) ∧
      ∀ D : Operators 𝕜 X →ₗ[𝕜] 𝕜, IsPointDerivation χ D → D ≠ 0 → ¬ Continuous D

/-- Corollary 5.7. Algebra homomorphisms are unital and linear over the given field.
Range equality encodes surjectivity onto exactly the two-dimensional algebra. -/
def Corollary57 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionFiveHypotheses 𝕜 X →
    ∃ χ : Operators 𝕜 X →ₐ[𝕜] 𝕜, IsScalarCharacter χ ∧
      (∀ n : ℕ, 0 < n → ∀ Φ : Operators 𝕜 X →ₐ[𝕜] Matrix (Fin n) (Fin n) 𝕜,
        Continuous Φ → ∀ T, Φ T = χ T • (1 : Matrix (Fin n) (Fin n) 𝕜)) ∧
      ∃ Φ : Operators 𝕜 X →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜,
        ¬ Continuous Φ ∧ Set.range Φ = DualNumberMatrices 𝕜

/-! ## 5.5. Commutators -/

/-- Proposition 5.8. Only the sum has to have finite rank. -/
def Proposition58 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionFiveHypotheses 𝕜 X →
    (∀ (T : Operators 𝕜 X) (h : IsFiniteRank T),
      IsSumOfCommutators T ↔ FiniteRankTrace T h = 0) ∧
    ∀ P : Operators 𝕜 X, IsRankOneProjection P → ¬ IsSumOfCommutators P

/-- Corollary 5.9. Closure is taken in operator norm. The quotient is algebraic. -/
def Corollary59 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionFiveHypotheses 𝕜 X →
    let C := CommutatorSpan 𝕜 X
    let N := NuclearPower 𝕜 X 1
    (∀ T : Operators 𝕜 X, T ∈ N ↔ IsNuclear T) ∧ C ≤ N ∧
    closure (C : Set (Operators 𝕜 X)) = {T | IsNuclear T} ∧
    QuotientDimension N C = Cardinal.continuum

/-! ## Index of the 21 numbered statements

The first two groups are definitionally the same as the original targets.
The last group has seven assertions over each field, a complex spectral lemma,
and one theorem with explicit real and complex versions.
-/

def SectionFiveOver (𝕜 : Type) [RCLike 𝕜] : Prop :=
  Proposition51 𝕜 ∧ Proposition54 𝕜 ∧ Corollary55 𝕜 ∧ Corollary56 𝕜 ∧
  Corollary57 𝕜 ∧ Proposition58 𝕜 ∧ Corollary59 𝕜

def SectionFiveResults : Prop :=
  SectionFiveOver ℝ ∧ SectionFiveOver ℂ ∧ Lemma52 ∧ Theorem53

def NumberedStatements : Prop :=
  ScalarPlusNuclear.MainResults ∧ ScalarPlusNuclear.IntermediateResults ∧ SectionFiveResults

/-! ## Further assertions in Section 5, separate from the numbered results -/

/-- A finite-dimensional decomposition, expressed by its ordered partial sum
projections. The increments are nonzero, and convergence is pointwise in norm. -/
def HasFiniteDimensionalDecomposition (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∃ P : ℕ → Operators 𝕜 X, P 0 = 0 ∧
    (∀ n, IsFiniteRank (P n) ∧ P n ≠ P (n + 1)) ∧
    (∀ m n, P m * P n = P (min m n)) ∧
    ∀ x : X, Tendsto (fun n => P n x) atTop (𝓝 x)

/-- The unnumbered consequences following Proposition 5.1. -/
def NoDecompositions (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionFiveHypotheses 𝕜 X →
    ¬ HasFiniteDimensionalDecomposition 𝕜 X ∧ ¬ HasSchauderBasis 𝕜 X

/-- The same a bounds the nuclear norm and gives the lower projection estimate.
The finite-corank alternative is stated as finite rank of I - P. -/
def ProjectionBounds (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionFiveHypotheses 𝕜 X →
    (∀ d : ℕ, 0 < d → ∃ P : Operators 𝕜 X, P * P = P ∧ IsFiniteRank P ∧
      Module.finrank 𝕜 (LinearMap.range P.toLinearMap) = d ∧ ‖P‖ ≤ 2 * Real.sqrt d) ∧
    ∃ a : ℝ, 0 < a ∧
      (∀ S : Operators 𝕜 X, IsNuclear S → NuclearBound S (a * ‖S‖)) ∧
      ∀ P : Operators 𝕜 X, P * P = P →
        (IsFiniteRank P ∨ IsFiniteRank (ContinuousLinearMap.id 𝕜 X - P)) ∧
        (IsFiniteRank P → (Module.finrank 𝕜 (LinearMap.range P.toLinearMap) : ℝ) ≤ a * ‖P‖ ^ 2)

/-- The strict squares in Willis's question and the degree-zero obstruction to
H-unitality. All three squares are algebraic. -/
def ProperSquares (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionFiveHypotheses 𝕜 X →
    (CompactPower 𝕜 X 2 < CompactPower 𝕜 X 1) ∧
    (AlgebraicPower (𝕜 := 𝕜) (X := X) IsApproximable 2 <
      AlgebraicPower (𝕜 := 𝕜) (X := X) IsApproximable 1) ∧
    (NuclearPower 𝕜 X 2 < NuclearPower 𝕜 X 1)

/-- Merge adjacent entries i and i+1 of a word of length n+2 in their original order. -/
def BarFace {A : Type} [Mul A] {n : ℕ} (x : Fin (n + 2) → A)
    (i j : Fin (n + 1)) : A :=
  if j < i then x j.castSucc else if j = i then x j.castSucc * x j.succ else x j.succ

/-- Exactness of the algebraic bar complex over the scalar field (Willis, (1)).
The map d n is δ_(n+2). Its values on pure tensors specify the entire linear map.
The final map onto the first tensor power is multiplication under the canonical
identification of that power with A. -/
def IsHUnital (𝕜 A : Type) [RCLike 𝕜] [NonUnitalRing A] [Module 𝕜 A]
    [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 A A] : Prop :=
  ∃ d : ∀ n : ℕ, TensorPower 𝕜 (n + 2) A →ₗ[𝕜] TensorPower 𝕜 (n + 1) A,
    (∀ (n : ℕ) (x : Fin (n + 2) → A),
      d n (PiTensorProduct.tprod 𝕜 x) =
        ∑ i : Fin (n + 1), (-1 : 𝕜) ^ i.val • PiTensorProduct.tprod 𝕜 (BarFace x i)) ∧
    Function.Surjective (d 0) ∧
    ∀ n, LinearMap.range (d (n + 1)) = LinearMap.ker (d n)

/-- The nonunital algebra here consists of exactly the nuclear operators. -/
def FailureOfHUnitality (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionFiveHypotheses 𝕜 X →
    ∃ A : NonUnitalSubalgebra 𝕜 (Operators 𝕜 X),
      (∀ T : Operators 𝕜 X, T ∈ A ↔ IsNuclear T) ∧ ¬ IsHUnital 𝕜 ↥A

/-- The algebraic quotient N(X) / N(X)², with no separation or completion. -/
abbrev FirstQuotient (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :=
  ↥(NuclearPower 𝕜 X 1) ⧸ (NuclearPower 𝕜 X 2).comap (NuclearPower 𝕜 X 1).subtype

/-- The formula in the proof of Corollary 5.6, using the algebraic dual. -/
def DerivationFormula {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (D : Operators 𝕜 X →ₗ[𝕜] 𝕜) (f : FirstQuotient 𝕜 X →ₗ[𝕜] 𝕜) : Prop :=
  ∀ (a : 𝕜) (S : NuclearPower 𝕜 X 1),
    D (a • ContinuousLinearMap.id 𝕜 X + S.val) = f (Submodule.Quotient.mk S)

def PointDerivationCorrespondence (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionFiveHypotheses 𝕜 X →
    ∀ χ : Operators 𝕜 X →ₐ[𝕜] 𝕜, IsScalarCharacter χ →
    (∀ D : Operators 𝕜 X →ₗ[𝕜] 𝕜,
      IsPointDerivation χ D ↔ ∃! f : FirstQuotient 𝕜 X →ₗ[𝕜] 𝕜, DerivationFormula D f) ∧
    (∀ f : FirstQuotient 𝕜 X →ₗ[𝕜] 𝕜,
      ∃! D : Operators 𝕜 X →ₗ[𝕜] 𝕜, IsPointDerivation χ D ∧ DerivationFormula D f)

/-- Connect the span in Corollary 5.9 to the finite sums in Proposition 5.8. -/
def CommutatorFacts (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionFiveHypotheses 𝕜 X →
    (∀ T : Operators 𝕜 X, T ∈ CommutatorSpan 𝕜 X ↔ IsSumOfCommutators T) ∧
    CommutatorSpan 𝕜 X ≤ NuclearPower 𝕜 X 2 ∧
    ∀ P : Operators 𝕜 X, IsRankOneProjection P →
      P ∈ closure {T : Operators 𝕜 X | IsSumOfCommutators T}

def FurtherAssertions (𝕜 : Type) [RCLike 𝕜] : Prop :=
  NoDecompositions 𝕜 ∧ ProjectionBounds 𝕜 ∧ ProperSquares 𝕜 ∧ FailureOfHUnitality 𝕜 ∧
  PointDerivationCorrespondence 𝕜 ∧ CommutatorFacts 𝕜

def ManuscriptStatements : Prop :=
  NumberedStatements ∧ FurtherAssertions ℝ ∧ FurtherAssertions ℂ

end ScalarPlusNuclear.Current
