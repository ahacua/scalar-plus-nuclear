import ScalarPlusNuclear.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The finite-dimensional input and the real construction

This file states the numbered results of Sections 2–7. The section numbers refer
to the manuscript. The definitions use the images of the intermediate spaces
inside the completed space, so the inclusions need no choices of representatives.
Indices of the finite-dimensional data and of list entries start at zero.
Stages and their origins start at one.
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear

/-! ## Section 2. Finite-dimensional data -/

/-- The inherited norm on a coordinate space is the supremum norm. -/
abbrev Coordinates (N : ℕ) := Fin N → ℝ

def meanL1 {N : ℕ} (x : Coordinates N) : ℝ :=
  (∑ t, |x t|) / (N : ℝ)

def meanPair {N : ℕ} (x y : Coordinates N) : ℝ :=
  (∑ t, x t * y t) / (N : ℝ)

/-- The middle summand is the range of the specified isometry. -/
structure ACBlock (d : ℕ) where
  N : ℕ
  positive : 0 < N
  W : Submodule ℝ (Coordinates N)
  R : Submodule ℝ (Coordinates N)
  I : Hilb ℝ d →ₗ[ℝ] Coordinates N

namespace ACBlock

variable {d : ℕ} (b : ACBlock d)

def H := LinearMap.range b.I
def V := b.W ⊔ b.H
def S := b.H ⊔ b.R

def row (t : Fin b.N) : Hilb ℝ d :=
  ∑ a : Fin d, b.I (unitVec ℝ a) t • unitVec ℝ a

/-- The adjoint for the probability normalisation of the scalar product. -/
def adjoint (z : Coordinates b.N) : Hilb ℝ d :=
  (b.N : ℝ)⁻¹ • ∑ t, z t • b.row t

def orthogonal {N : ℕ} (U V : Submodule ℝ (Coordinates N)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, meanPair u v = 0

def admissible (κ : ℝ) : Prop :=
  (∀ h, meanPair (b.I h) (b.I h) = ‖h‖ ^ 2) ∧
  b.V ⊔ b.R = ⊤ ∧
  orthogonal b.W b.H ∧ orthogonal b.H b.R ∧ orthogonal b.W b.R ∧
  ∀ z, z ∈ b.V ∨ z ∈ b.S → κ * Real.sqrt (meanPair z z) ≤ meanL1 z

/-- Quantifying over all bounds avoids putting two different norms on the
same subtype. The source carries its mean ℓ₁ norm and the target its sup norm. -/
def extension {N N' : ℕ} (U : Submodule ℝ (Coordinates N))
    (V : Submodule ℝ (Coordinates N')) (M : ℝ) : Prop :=
  ∀ (T : U →ₗ[ℝ] V) (c : ℝ), 0 ≤ c →
    (∀ u : U, ‖T u‖ ≤ c * meanL1 u.val) →
    ∃ L : Coordinates N →ₗ[ℝ] V,
      (∀ u : U, L u.val = T u) ∧ ∀ z, ‖L z‖ ≤ M * c * meanL1 z

def rowAverage (φ : Hilb ℝ d → ℝ) : ℝ :=
  (∑ t, φ (b.row t)) / (b.N : ℝ)

end ACBlock

/-- One sequence of compatible choices, including both extensions and the
convergence along every constant-dimension subsequence. -/
def ACConditions (κ M : ℝ) (dim : ℕ → ℕ) (b : ∀ j, ACBlock (dim j)) : Prop :=
  (∀ j, (b j).admissible κ) ∧
  (∀ i j, i < j →
    ACBlock.extension (b j).S (b i).R M ∧ ACBlock.extension (b j).V (b i).V M) ∧
  ∀ (d : ℕ) (u : ℕ → ℕ), StrictMono u → ∀ hd : ∀ j, dim (u j) = d,
    ∀ φ : Hilb ℝ d → ℝ, (∃ c, LipschitzWith c φ) →
      (∀ (a : ℝ), 0 ≤ a → ∀ x, φ (a • x) = a * φ x) →
      Tendsto (fun j => (cast (congrArg ACBlock (hd j)) (b (u j))).rowAverage φ)
        atTop (𝓝 (∫ x, φ x ∂(stdGaussian (Hilb ℝ d))))

/-- Lemma 2.1 (Aznay and Chabbabi). The choice at j may use the previous
requests and the present one, but cannot see any future request. -/
def Lemma21 : Prop :=
  ∃ κ M : ℝ, 0 < κ ∧ 1 ≤ M ∧
    ∃ chooseBlock : List ℕ → (d : ℕ) → ACBlock d,
      ∀ dim : ℕ → ℕ, (∀ j, 0 < dim j) →
        ACConditions κ M dim (fun j => chooseBlock ((List.range j).map dim) (dim j))

/-- Different branches may use different subsets of this same sequence. -/
structure ACRun where
  κ : ℝ
  M : ℝ
  κ_pos : 0 < κ
  M_ge : 1 ≤ M
  dim : ℕ → ℕ
  dim_pos : ∀ j, 0 < dim j
  block : ∀ j, ACBlock (dim j)
  valid : ACConditions κ M dim block

def ACRun.B (r : ACRun) : ℝ := (2 * r.M + 2) / r.κ

/-! ## Section 3. Operators on the lists and the quotient steps -/

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A graph retains the original pair. An extra contraction has no second map. -/
structure Entry (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) where
  d : ℕ
  L : Hilb ℝ d →L[ℝ] X
  U : Option (Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n))

def Entry.operator {n : ℕ} (e : Entry X n) (J : Hilb ℝ (2 * n) →L[ℝ] X) :
    Hilb ℝ e.d →L[ℝ] X :=
  match e.U with
  | none => e.L
  | some U => e.L + J.comp U

def IsContractionInto {d : ℕ} (E : Submodule ℝ X) (L : Hilb ℝ d →L[ℝ] X) : Prop :=
  ‖L‖ ≤ 1 ∧ ∀ h, L h ∈ E

def GraphPair {n d : ℕ} (E : Submodule ℝ X) (L : Hilb ℝ d →L[ℝ] X)
    (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)) : Prop :=
  0 < d ∧ d ≤ 2 * n ∧ IsContractionInto E L ∧ ∀ h, ‖U h‖ = ‖h‖

def Entry.allowed {n : ℕ} (e : Entry X n) (E : Submodule ℝ X) : Prop :=
  match e.U with
  | none => 0 < e.d ∧ e.d ≤ n ∧ IsContractionInto E e.L
  | some U => GraphPair E e.L U

/-- Density for pairs is in both operator norms, with a separate density
condition for the additional contractions. -/
def StageList {n : ℕ} (E : Submodule ℝ X) (l : ℕ → Entry X n) : Prop :=
  (∀ k, (l k).allowed E) ∧
  (∀ (d : ℕ) (L : Hilb ℝ d →L[ℝ] X) (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
    GraphPair E L U → ∀ ε : ℝ, 0 < ε →
    ∃ (k : ℕ) (L' : Hilb ℝ d →L[ℝ] X) (U' : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
      l k = ⟨d, L', some U'⟩ ∧ ‖L - L'‖ < ε ∧ ‖U - U'‖ < ε) ∧
  ∀ (d : ℕ) (L : Hilb ℝ d →L[ℝ] X), 0 < d → d ≤ n → IsContractionInto E L →
    ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (L' : Hilb ℝ d →L[ℝ] X),
      l k = ⟨d, L', none⟩ ∧ ‖L - L'‖ < ε

/-- Intrinsic description of (3.1). The sum is the whole next subspace and
its norm is exactly the quotient norm. The map C realises y ↦ [0,y]. -/
def QuotientStep {d : ℕ} (η : ℝ) (b : ACBlock d) (D : Hilb ℝ d →L[ℝ] X)
    (P Q : Submodule ℝ X) : Prop :=
  ‖D‖ ≤ 2 ∧ (∀ h, D h ∈ P) ∧
  ∃ C : Coordinates b.N →ₗ[ℝ] X, Q = P ⊔ LinearMap.range C ∧
    (∀ v ∈ b.V, C v = η • D (b.adjoint v)) ∧
    ∀ x ∈ P, ∀ y : Coordinates b.N, ‖x + C y‖ =
      ⨅ v : b.V, ‖x - η • D (b.adjoint v.val)‖ + meanL1 (y + v.val)

/-- At stage n, use the k-th entry on the list originating at i. -/
def Scheduled (n i k : ℕ) : Prop := 0 < i ∧ i ≤ n ∧ k < n

def NextSpace (E : ℕ → Submodule ℝ X) (P : ℕ → ℕ → ℕ → Submodule ℝ X)
    (n i k : ℕ) : Submodule ℝ X :=
  if k + 1 < n then P n i (k + 1)
  else if i < n then P n (i + 1) 0
  else E (n + 1)

/-- A realisation inside X of the increasing chain of Section 3. The index
function is strictly increasing in the prescribed order, allowing gaps. -/
structure Construction (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  η : ℝ
  η_pos : 0 < η
  small : (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2
  E : ℕ → Submodule ℝ X
  J : ∀ n, Hilb ℝ (2 * n) →L[ℝ] X
  entries : ∀ n, ℕ → Entry X n
  P : ℕ → ℕ → ℕ → Submodule ℝ X
  idx : ℕ → ℕ → ℕ → ℕ
  initial : E 1 = ⊥
  finiteStage : ∀ n, 0 < n → FiniteDimensional ℝ (E n)
  dense : Dense {x : X | ∃ n, 0 < n ∧ x ∈ E n}
  hilbertSum : ∀ n, 0 < n → ∀ x ∈ E n, ∀ h, ‖x + J n h‖ = ‖x‖ + ‖h‖
  first : ∀ n, 0 < n → P n 1 0 = E n ⊔ LinearMap.range (J n).toLinearMap
  lists : ∀ n, 0 < n → StageList (E n) (entries n)
  ordered : ∀ n i k m p q, Scheduled n i k → Scheduled m p q →
    (n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q)))) → idx n i k < idx m p q
  agreement : ∀ n i k, Scheduled n i k → r.dim (idx n i k) = (entries i k).d
  quotient : ∀ n i k (h : Scheduled n i k),
    QuotientStep η (cast (congrArg ACBlock (agreement n i k h)) (r.block (idx n i k)))
      ((entries i k).operator (J i)) (P n i k) (NextSpace E P n i k)

variable {r : ACRun}

def Construction.K (c : Construction r X) : ℝ := r.B / c.η

/-- Lemma 3.1. -/
def Lemma31 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Construction r X → HasSchurProperty ℝ X

/-! ## Section 4. The two lifting assertions -/

/-- The coordinate functionals have squared norms summing to at most one. -/
def CoordinateBound {d : ℕ} (F : X →L[ℝ] Hilb ℝ d) : Prop :=
  (∑ a : Fin d, ‖(EuclideanSpace.proj a).comp F‖ ^ 2) ≤ 1

/-- For a skipped index j, the space immediately before the next used
index is the domain in the lifting assertion. -/
def Construction.firstFrom (c : Construction r X) (j n i k : ℕ) : Prop :=
  Scheduled n i k ∧ j ≤ c.idx n i k ∧
    ∀ m p q, Scheduled m p q → j ≤ c.idx m p q → c.idx n i k ≤ c.idx m p q

/-- Express annihilation on the original graph in the ambient space X. -/
def KillsRange {d : ℕ} {P : Submodule ℝ X} (D : Hilb ℝ d →L[ℝ] X)
    (A : P →L[ℝ] Y) : Prop :=
  ∀ x : P, x.val ∈ Set.range D → A x = 0

/-- Lemma 4.1. The same lift can preserve the vanishing on a graph when
the index j is used for that graph. -/
def Lemma41 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (j n i k : ℕ), c.firstFrom j n i k →
    ∀ F : c.P n i k →L[ℝ] Hilb ℝ (r.dim j), CoordinateBound F →
      ∃ A : c.P n i k →L[ℝ] (r.block j).V,
        (∀ x, (r.block j).adjoint (A x).val = F x) ∧ ‖A‖ ≤ r.B ∧
        (c.idx n i k = j → (c.entries i k).U.isSome = true →
          KillsRange ((c.entries i k).operator (c.J i)) F →
          KillsRange ((c.entries i k).operator (c.J i)) A)

/-! ## Section 5. The trace estimate and graph distances -/

def Construction.skips (c : Construction r X) (j : ℕ) : Prop :=
  ∀ n i k, Scheduled n i k → c.idx n i k ≠ j

def TraceBound {d : ℕ} (D : Hilb ℝ d →L[ℝ] X) (T : X →L[ℝ] Y)
    (F : Y →L[ℝ] Hilb ℝ d) (K : ℝ) : Prop :=
  |LinearMap.trace ℝ (Hilb ℝ d) (F.comp (T.comp D)).toLinearMap| ≤ K * ‖T‖

/-- Lemma 5.1. Stating the two cases separately keeps the endomorphism
case on one space and uses exactly the same finite-dimensional run in both. -/
def Lemma51 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (i k : ℕ), 0 < i →
    let e := c.entries i k
    let D := e.operator (c.J i)
    (e.U.isSome = true → ∀ (T : X →L[ℝ] X) (F : X →L[ℝ] Hilb ℝ e.d),
      CoordinateBound F → F.comp D = 0 → TraceBound D T F c.K) ∧
    (∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (c' : Construction r Y),
      Set.Infinite {j | c'.skips j ∧ ∃ n, Scheduled n i k ∧ c.idx n i k = j} →
      ∀ (T : X →L[ℝ] Y) (F : Y →L[ℝ] Hilb ℝ e.d),
        CoordinateBound F → TraceBound D T F c.K)

/-- Corollary 5.2, for all graph pairs, including pairs outside the lists. -/
def Corollary52 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (n d : ℕ) (L : Hilb ℝ d →L[ℝ] X)
    (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)), 0 < n → GraphPair (c.E n) L U →
    ∀ T : X →L[ℝ] X,
      let D := L + (c.J n).comp U
      Real.sqrt (∑ a : Fin d, Metric.infDist (T (D (unitVec ℝ a))) (Set.range D) ^ 2)
        ≤ c.K * ‖T‖

/-! ## Section 6. Scalar approximation -/

/-- Lemma 6.1. The scalar here may depend on the Euclidean summand. -/
def Lemma61 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (T : X →L[ℝ] X) (n : ℕ), 0 < n →
    ∃ a : ℝ, |a| ≤ 2 * ‖T‖ ∧
      Real.sqrt (∑ i : Fin (2 * n), ‖(T - a • ContinuousLinearMap.id ℝ X)
        (c.J n (unitVec ℝ i))‖ ^ 2) ≤ 17 * c.K * ‖T‖

/-- Proposition 6.2. One scalar works simultaneously for all test maps. -/
def Proposition62 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (T : X →L[ℝ] X),
    ∃ a : ℝ, PiTwoBound (T - a • ContinuousLinearMap.id ℝ X) (90 * c.K * ‖T‖)

/-! ## Section 7. Cotype and nuclearity -/

/-- Lemma 7.1. -/
def Lemma71 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Construction r X → HasCotypeTwo ℝ X ∧ HasCotypeTwo ℝ (Dual ℝ X)

/-- The Banach adjoint is precomposition with V. -/
def realAdjoint (V : X →L[ℝ] Y) : Dual ℝ Y →L[ℝ] Dual ℝ X :=
  (ContinuousLinearMap.compL ℝ X Y ℝ).flip V

/-- Lemma 7.2. The second bound includes arbitrary real Hilbert spaces. -/
def Lemma72 : Prop :=
  ∀ (r : ACRun) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (c : Construction r Y),
    (∀ (m : ℕ) (Q : Y →L[ℝ] Hilb ℝ m), PiTwoBound Q (90 * c.K * ‖Q‖)) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (V : H →L[ℝ] Y), PiTwoBound (realAdjoint V) (90 * c.K * ‖V‖))

/-- Proposition 7.3. The same constant works for all operators S and all
upper bounds b for their absolutely 2-summing norms. -/
def Proposition73 : Prop :=
  ∀ (r : ACRun) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    Construction r Y →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      HasCotypeTwo ℝ E →
      ∃ c : ℝ, 0 < c ∧ ∀ (S : E →L[ℝ] Y) (b : ℝ), PiTwoBound S b →
        IsNuclear S ∧ NuclearBound S (c * b)

end ScalarPlusNuclear
