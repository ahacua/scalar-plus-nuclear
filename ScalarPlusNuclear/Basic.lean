import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! Definitions for the scalar-plus-nuclear problem. All spaces are in Type 0. -/

noncomputable section
open Filter Topology
namespace ScalarPlusNuclear

abbrev Hilb (𝕜 : Type) [RCLike 𝕜] (d : ℕ) := EuclideanSpace 𝕜 (Fin d)

def unitVec (𝕜 : Type) [RCLike 𝕜] {d : ℕ} (i : Fin d) : Hilb 𝕜 d :=
  EuclideanSpace.single i 1

abbrev Dual (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] := E →L[𝕜] 𝕜

section Operators
variable {𝕜 : Type} [RCLike 𝕜] {E F : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An absolutely convergent series of rank-one maps in operator norm. -/
def Represents (T : E →L[𝕜] F) (f : ℕ → Dual 𝕜 E) (y : ℕ → F) : Prop :=
  Summable (fun i => ‖f i‖ * ‖y i‖) ∧
  HasSum (fun i => (f i).smulRight (y i)) T

def IsNuclear (T : E →L[𝕜] F) : Prop :=
  ∃ (f : ℕ → Dual 𝕜 E) (y : ℕ → F), Represents T f y

/-- The nuclear norm is at most C. The infimum need not be attained. -/
def NuclearBound (T : E →L[𝕜] F) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ (f : ℕ → Dual 𝕜 E) (y : ℕ → F),
    Represents T f y ∧ (∑' i, ‖f i‖ * ‖y i‖) < C + ε

/-- The closed ball of the absolutely 2-summing norm, using Section 2's test maps. -/
def PiTwoBound (T : E →L[𝕜] F) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (d : ℕ) (L : Hilb 𝕜 d →L[𝕜] E), ‖L‖ ≤ 1 →
    Real.sqrt (∑ i : Fin d, ‖T (L (unitVec 𝕜 i))‖ ^ 2) ≤ C

def IsTwoSumming (T : E →L[𝕜] F) : Prop := ∃ C : ℝ, PiTwoBound T C

/-- The extended nuclear norm is infinite if there is no nuclear representation. -/
def nuclearNorm (T : E →L[𝕜] F) : ENNReal :=
  ⨅ (f : ℕ → Dual 𝕜 E) (y : ℕ → F) (_ : Represents T f y),
    ENNReal.ofReal (∑' i, ‖f i‖ * ‖y i‖)

/-- The extended 2-summing norm is infinite if no finite bound works. -/
def piTwoNorm (T : E →L[𝕜] F) : ENNReal :=
  ⨅ (C : ℝ) (_ : PiTwoBound T C), ENNReal.ofReal C

def IsStrictlySingular (T : E →L[𝕜] F) : Prop :=
  ∀ U : Submodule 𝕜 E, ¬ FiniteDimensional 𝕜 U →
    ∀ c : ℝ, 0 < c → ∃ x ∈ U, ‖T x‖ < c * ‖x‖

def IsFiniteRank (T : E →L[𝕜] F) : Prop :=
  FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)

def IsApproximable (T : E →L[𝕜] F) : Prop :=
  T ∈ closure {S : E →L[𝕜] F | IsFiniteRank S}

end Operators

section Spaces
variable (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def HasSchurProperty : Prop :=
  ∀ (x : ℕ → E) (y : E), (∀ f : Dual 𝕜 E, Tendsto (fun n => f (x n)) atTop (𝓝 (f y))) →
    Tendsto x atTop (𝓝 y)

/-- Cotype two with the uniform average over all Rademacher sign vectors. -/
def HasCotypeTwo : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (x : Fin d → E),
    Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ C *
      ((∑ s : Fin d → Bool, ‖∑ i, (if s i then (1 : 𝕜) else -1) • x i‖) / (2 : ℝ) ^ d)

def HasScalarPlusStrictlySingularProperty : Prop :=
  ∀ T : E →L[𝕜] E, ∃ a : 𝕜, IsStrictlySingular (T - a • ContinuousLinearMap.id 𝕜 E)

def HasScalarPlusCompactProperty : Prop :=
  ∀ T : E →L[𝕜] E, ∃ a : 𝕜, IsCompactOperator ⇑(T - a • ContinuousLinearMap.id 𝕜 E)

def HasScalarPlusNuclearProperty : Prop :=
  ∀ T : E →L[𝕜] E, ∃ a : 𝕜, IsNuclear (T - a • ContinuousLinearMap.id 𝕜 E)

def HasCompactApproximationProperty : Prop :=
  ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ T : E →L[𝕜] E, IsCompactOperator T ∧ ∀ x ∈ K, ‖T x - x‖ < ε

end Spaces
end ScalarPlusNuclear
