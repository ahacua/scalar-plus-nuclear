import ScalarPlusNuclear.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.SetTheory.Cardinal.Continuum

/-! Section 9. The hypotheses concern an arbitrary space with the property.
No hypotheses about the construction or separability are imposed implicitly. -/

noncomputable section
open Filter Topology
namespace ScalarPlusNuclear

abbrev Operators (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :=
  X →L[𝕜] X

section Definitions
variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

def SectionNineHypotheses (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ¬ FiniteDimensional 𝕜 X ∧ HasScalarPlusNuclearProperty 𝕜 X

/-- Scalar extraction, including uniqueness, without choosing a witness in advance. -/
def IsScalarCharacter (χ : Operators 𝕜 X →ₐ[𝕜] 𝕜) : Prop :=
  ∀ (T : Operators 𝕜 X) (a : 𝕜),
    IsNuclear (T - a • ContinuousLinearMap.id 𝕜 X) ↔ a = χ T

def NontrivialClosedIdeal (I : Submodule 𝕜 (Operators 𝕜 X)) : Prop :=
  I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsClosed (I : Set (Operators 𝕜 X)) ∧
  ∀ A B : Operators 𝕜 X, B ∈ I → A * B ∈ I ∧ B * A ∈ I

/-- The scalar field and space arguments determine the ambient algebra. -/
def CompactIsUniqueIdeal (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∃ I : Submodule 𝕜 (Operators 𝕜 X), NontrivialClosedIdeal I ∧
    (∀ T : Operators 𝕜 X, T ∈ I ↔ IsCompactOperator T) ∧
    ∀ J : Submodule 𝕜 (Operators 𝕜 X), NontrivialClosedIdeal J → J = I

/-- Point derivations are algebraic linear maps. Continuity is a separate condition. -/
def IsPointDerivation (χ : Operators 𝕜 X →ₐ[𝕜] 𝕜) (D : Operators 𝕜 X →ₗ[𝕜] 𝕜) : Prop :=
  ∀ A B : Operators 𝕜 X, D (A * B) = χ A * D B + D A * χ B

/-- The order of factors matters. Only finite linear combinations are taken. -/
def AlgebraicPower (P : Operators 𝕜 X → Prop) (r : ℕ) : Submodule 𝕜 (Operators 𝕜 X) :=
  Submodule.span 𝕜 {T | ∃ L : List (Operators 𝕜 X),
    L.length = r ∧ (∀ A ∈ L, P A) ∧ L.prod = T}

def CompactPower (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (r : ℕ) : Submodule 𝕜 (Operators 𝕜 X) :=
  AlgebraicPower (fun T => IsCompactOperator T) r

/-- Algebraic dimension of U modulo the part of V in U, with no closure. -/
def QuotientDimension (U V : Submodule 𝕜 (Operators 𝕜 X)) : Cardinal :=
  Module.rank 𝕜 (↥U ⧸ V.comap U.subtype)

def IsSumOfCommutators (T : Operators 𝕜 X) : Prop :=
  ∃ (n : ℕ) (A B : Fin n → Operators 𝕜 X),
    T = ∑ i, (A i * B i - B i * A i)

/-- Restrict to the range, so the trace below is used only in finite dimension. -/
def FiniteRankTrace (T : Operators 𝕜 X) (_h : IsFiniteRank T) : 𝕜 :=
  LinearMap.trace 𝕜 (LinearMap.range T.toLinearMap)
    (T.toLinearMap.rangeRestrict.comp (LinearMap.range T.toLinearMap).subtype)

def IsRankOneProjection (T : Operators 𝕜 X) : Prop :=
  T * T = T ∧ Module.rank 𝕜 (LinearMap.range T.toLinearMap) = 1

end Definitions

/-- Nonzero eigenvalues counted with algebraic multiplicity. A finite-dimensionality
clause prevents the convention finrank = 0 in infinite dimension from losing terms. -/
def EigenvaluesInLp {E : Type} [AddCommGroup E] [Module ℂ E]
    (T : Module.End ℂ E) (p : ℝ) : Prop :=
  (∀ z : ℂ, z ≠ 0 → FiniteDimensional ℂ (Module.End.maxGenEigenspace T z)) ∧
  Summable (fun z : {z : ℂ // z ≠ 0} =>
    (Module.finrank ℂ (Module.End.maxGenEigenspace T z.val) : ℝ) * ‖z.val‖ ^ p)

/-- The real operator is extended to ℂ ⊗[ℝ] X to count its complex eigenvalues.
The tensor product here is over a finite extension, so no tensor norm is needed. -/
def RealEigenvaluesInLp {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Operators ℝ X) (p : ℝ) : Prop :=
  EigenvaluesInLp (LinearMap.baseChange ℂ T.toLinearMap) p

/-- Proposition 9.1, including failure of the compact approximation property. -/
def Proposition91 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionNineHypotheses 𝕜 X →
    (∀ T : Operators 𝕜 X, (IsApproximable T ↔ IsCompactOperator T) ∧
      (IsCompactOperator T ↔ IsNuclear T)) ∧
    CompactIsUniqueIdeal 𝕜 X ∧
    (∃ χ : Operators 𝕜 X →ₐ[𝕜] 𝕜, IsScalarCharacter χ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ T : Operators 𝕜 X,
        NuclearBound (T - χ T • ContinuousLinearMap.id 𝕜 X) (C * ‖T‖)) ∧
    ¬ HasCompactApproximationProperty 𝕜 X

/-- Projection estimates immediately after Proposition 9.1. -/
def ProjectionEstimates (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionNineHypotheses 𝕜 X →
    ∃ a : ℝ, 0 < a ∧ ∀ P : Operators 𝕜 X, P * P = P →
      (IsFiniteRank P ∨ IsFiniteRank (ContinuousLinearMap.id 𝕜 X - P)) ∧
      (IsFiniteRank P → (Module.finrank 𝕜 (LinearMap.range P.toLinearMap) : ℝ) ≤ a * ‖P‖ ^ 2)

/-- A Schauder basis uses ordered partial sums, with unique coefficients. -/
def HasSchauderBasis (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∃ e : ℕ → X, ∀ x : X, ∃! a : ℕ → 𝕜,
    Tendsto (fun n => ∑ i ∈ Finset.range n, a i • e i) atTop (𝓝 x)

def NoSchauderBasis (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionNineHypotheses 𝕜 X → ¬ HasSchauderBasis 𝕜 X

/-- Lemma 9.2 is for arbitrary complex Banach spaces. -/
def Lemma92 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
    ∀ r : ℕ, 0 < r → ∀ T : Operators ℂ E, T ∈ AlgebraicPower IsNuclear r →
      EigenvaluesInLp T.toLinearMap (2 / (r : ℝ))

/-- The density and dimension assertions of Theorem 9.3. -/
def PowerQuotients (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionNineHypotheses 𝕜 X →
    ∀ r : ℕ, 0 < r →
      let U := CompactPower 𝕜 X r
      let V := CompactPower 𝕜 X (r + 1)
      V ≤ U ∧ closure (U : Set (Operators 𝕜 X)) = {T : Operators 𝕜 X | IsCompactOperator T} ∧
      Cardinal.continuum ≤ QuotientDimension U V ∧
      (TopologicalSpace.SeparableSpace X → QuotientDimension U V = Cardinal.continuum)

/-- One and the same witness works for every positive power and exponent below 2/r. -/
def SharpPowersReal : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    SectionNineHypotheses ℝ X →
    ∃ S : Operators ℝ X, IsCompactOperator S ∧ ∀ r : ℕ, 0 < r →
      ∀ p : ℝ, 0 < p → p < 2 / (r : ℝ) → ¬ RealEigenvaluesInLp (S ^ r) p

def SharpPowersComplex : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
    SectionNineHypotheses ℂ X →
    ∃ S : Operators ℂ X, IsCompactOperator S ∧ ∀ r : ℕ, 0 < r →
      ∀ p : ℝ, 0 < p → p < 2 / (r : ℝ) → ¬ EigenvaluesInLp (S ^ r).toLinearMap p

def Theorem93 : Prop :=
  (PowerQuotients ℝ ∧ SharpPowersReal) ∧ (PowerQuotients ℂ ∧ SharpPowersComplex)

/-- Corollary 9.4. The character is included in the existential assertion. -/
def Corollary94 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionNineHypotheses 𝕜 X →
    ∃ χ : Operators 𝕜 X →ₐ[𝕜] 𝕜, IsScalarCharacter χ ∧
      (∃ D : Operators 𝕜 X →ₗ[𝕜] 𝕜, IsPointDerivation χ D ∧ ¬ Continuous D) ∧
      (∀ D : Operators 𝕜 X →ₗ[𝕜] 𝕜, IsPointDerivation χ D → Continuous D → D = 0)

/-- Proposition 9.5. The commutators may have arbitrary bounded factors. -/
def Proposition95 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    SectionNineHypotheses 𝕜 X →
    (∀ (T : Operators 𝕜 X) (h : IsFiniteRank T),
      IsSumOfCommutators T ↔ FiniteRankTrace T h = 0) ∧
    ∀ P : Operators 𝕜 X, IsRankOneProjection P → ¬ IsSumOfCommutators P

end ScalarPlusNuclear
