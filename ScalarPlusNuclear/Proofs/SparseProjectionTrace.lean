import ScalarPlusNuclear.Proofs.SparseProjectionMasks
import ScalarPlusNuclear.Proofs.SparseGramComparison
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

/-- Coordinate matrix of orthogonal projection for the Euclidean inner product. -/
def submoduleProjectionMatrix (V : Submodule ℝ (Hilb ℝ n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm V.starProjection

@[simp] theorem toEuclideanCLM_submoduleProjectionMatrix (V : Submodule ℝ (Hilb ℝ n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (submoduleProjectionMatrix V) = V.starProjection :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply _

@[simp] theorem transpose_submoduleProjectionMatrix (V : Submodule ℝ (Hilb ℝ n)) :
    (submoduleProjectionMatrix V)ᵀ = submoduleProjectionMatrix V := by
  have h : star (submoduleProjectionMatrix V) = submoduleProjectionMatrix V := by
    let f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    apply f.injective
    change f (star (submoduleProjectionMatrix V)) = f (submoduleProjectionMatrix V)
    dsimp only [f]
    rw [map_star, toEuclideanCLM_submoduleProjectionMatrix]
    exact (isSelfAdjoint_starProjection V).star_eq
  ext i j
  simpa [Matrix.star_apply] using congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) h

@[simp] theorem submoduleProjectionMatrix_mul_self (V : Submodule ℝ (Hilb ℝ n)) :
    submoduleProjectionMatrix V * submoduleProjectionMatrix V = submoduleProjectionMatrix V := by
  let f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  apply f.injective
  change f (submoduleProjectionMatrix V * submoduleProjectionMatrix V) = f (submoduleProjectionMatrix V)
  dsimp only [f]
  rw [map_mul, toEuclideanCLM_submoduleProjectionMatrix]
  exact V.isIdempotentElem_starProjection

private theorem matrixOnColumns_frobeniusEncode (U : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin m) ℝ) :
    matrixOnColumns (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) U) (frobeniusEncode E) =
      frobeniusEncode (U * E) := by
  ext ⟨i,j⟩
  rw [matrixOnColumns_apply]
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) U
    (euclideanColumn (frobeniusEncode E) j)).ofLp i = (U * E) i j
  rw [Matrix.ofLp_toEuclideanCLM]
  rfl

private theorem matrixOnRows_frobeniusEncode (P : Matrix (Fin m) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin m) ℝ) :
    matrixOnRows (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) P) (frobeniusEncode E) =
      frobeniusEncode (E * Pᵀ) := by
  ext ⟨i,j⟩
  rw [matrixOnRows_apply]
  change (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) P
    (euclideanRow (frobeniusEncode E) i)).ofLp j = (E * Pᵀ) i j
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem frobenius_inner_eq_trace_transpose {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    ⟪frobeniusEncode A, frobeniusEncode B⟫_ℝ = (Aᵀ * B).trace := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Fintype.sum_prod_type, frobeniusEncode, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem trace_frobenius_norm_sq (E : Matrix (Fin n) (Fin m) ℝ) :
    (Eᵀ * E).trace = ‖frobeniusEncode E‖ ^ 2 := by
  rw [Matrix.trace, frobeniusEncode_norm_sq]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  exact Finset.sum_comm

private theorem trace_left_projection_norm_sq (U : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (hUt : Uᵀ = U) (hUid : U * U = U) :
    (U * (X * Xᵀ)).trace = ‖frobeniusEncode (U * X)‖ ^ 2 := by
  have hmul : (U * X)ᵀ * (U * X) = Xᵀ * (U * X) := by
    rw [Matrix.transpose_mul, hUt, Matrix.mul_assoc, ← Matrix.mul_assoc U U X, hUid]
  rw [← trace_frobenius_norm_sq, hmul]
  exact Matrix.trace_mul_cycle' U X Xᵀ

theorem centeredProjection_pairing_eq (V : Submodule ℝ (Hilb ℝ n))
    (Q : Submodule ℝ (Hilb ℝ m)) (E : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) :
    ⟪frobeniusEncode (submoduleProjectionMatrix V - α • 1),
      frobeniusEncode (E * submoduleProjectionMatrix Q * Eᵀ)⟫_ℝ =
      ‖matrixOnColumns V.starProjection (matrixOnRows Q.starProjection (frobeniusEncode E))‖ ^ 2 -
        α * ‖matrixOnRows Q.starProjection (frobeniusEncode E)‖ ^ 2 := by
  let U := submoduleProjectionMatrix V
  let P := submoduleProjectionMatrix Q
  let X := E * P
  have hp : X * Xᵀ = E * P * Eᵀ := by
    rw [Matrix.transpose_mul]
    change E * P * (Pᵀ * Eᵀ) = E * P * Eᵀ
    rw [show Pᵀ = P from transpose_submoduleProjectionMatrix Q,
      ← Matrix.mul_assoc, Matrix.mul_assoc E, show P * P = P from submoduleProjectionMatrix_mul_self Q]
  have hr : matrixOnRows Q.starProjection (frobeniusEncode E) = frobeniusEncode X := by
    rw [← toEuclideanCLM_submoduleProjectionMatrix Q, matrixOnRows_frobeniusEncode,
      transpose_submoduleProjectionMatrix]
  have hl : matrixOnColumns V.starProjection (frobeniusEncode X) = frobeniusEncode (U * X) := by
    rw [← toEuclideanCLM_submoduleProjectionMatrix V, matrixOnColumns_frobeniusEncode]
  rw [hr, hl, ← hp, frobeniusEncode_sub, frobeniusEncode_smul, inner_sub_left, real_inner_smul_left]
  rw [frobenius_inner_eq_trace_transpose, frobenius_inner_eq_trace_transpose,
    show Uᵀ = U from transpose_submoduleProjectionMatrix V, Matrix.transpose_one, Matrix.one_mul,
    trace_left_projection_norm_sq U X (transpose_submoduleProjectionMatrix V)
      (submoduleProjectionMatrix_mul_self V), Matrix.trace_mul_comm X Xᵀ, trace_frobenius_norm_sq]

/-- The centered quadratic projection estimate on the sparse unit sphere. -/
def CenteredSparseProjectionBound (U : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (σ α ξ : ℝ) : Prop :=
  ∀ E : Matrix (Fin n) (Fin m) ℝ, ‖frobeniusEncode E‖ = 1 →
    (∀ j, ((Finset.univ.filter fun i => E i j ≠ 0).card : ℝ) ≤ σ * n) →
    ⟪frobeniusEncode (U - α • 1), frobeniusEncode (E * P * Eᵀ)⟫_ℝ ≤ ξ

theorem sparseColumnProjectionUpper_of_centeredSparseProjectionBound
    (V : Submodule ℝ (Hilb ℝ n)) (Q : Submodule ℝ (Hilb ℝ m)) {σ α ξ : ℝ}
    (h : CenteredSparseProjectionBound (submoduleProjectionMatrix V) (submoduleProjectionMatrix Q) σ α ξ) :
    SparseColumnProjectionUpper V Q σ α ξ := by
  classical
  intro A hA
  let E : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => A (i,j)
  have he : frobeniusEncode E = A := rfl
  by_cases hzero : A = 0
  · simp [hzero]
  let a := ‖A‖
  have ha : 0 < a := norm_pos_iff.mpr hzero
  let F := a⁻¹ • E
  have hF : ‖frobeniusEncode F‖ = 1 := by
    rw [show F = a⁻¹ • E from rfl, frobeniusEncode_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha), he, inv_mul_cancel₀ ha.ne']
  have hFsupport (j : Fin m) : ((Finset.univ.filter fun i => F i j ≠ 0).card : ℝ) ≤ σ * n := by
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hA j)
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hne := (Finset.mem_filter.mp hi).2
    intro hz
    exact hne (by simp [F, E, hz])
  have hnorm := h F hF hFsupport
  rw [centeredProjection_pairing_eq] at hnorm
  have hscale : A = a • frobeniusEncode F := by
    rw [show F = a⁻¹ • E from rfl, frobeniusEncode_smul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, he]
  conv_lhs => rw [hscale]
  conv_rhs => rw [hscale]
  simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow, hF, mul_one]
  nlinarith [mul_le_mul_of_nonneg_left hnorm (sq_nonneg a)]

/-- The centered estimate defines a closed event in the matrix entries. -/
theorem isClosed_centeredSparseProjectionBound (P : Matrix (Fin m) (Fin m) ℝ) (σ α ξ : ℝ) :
    IsClosed {U : Matrix (Fin n) (Fin n) ℝ | CenteredSparseProjectionBound U P σ α ξ} := by
  classical
  let SparseUnit := {E : Matrix (Fin n) (Fin m) ℝ // ‖frobeniusEncode E‖ = 1 ∧
    ∀ j, ((Finset.univ.filter fun i => E i j ≠ 0).card : ℝ) ≤ σ * n}
  have heq : {U : Matrix (Fin n) (Fin n) ℝ | CenteredSparseProjectionBound U P σ α ξ} =
      ⋂ E : SparseUnit, {U | ⟪frobeniusEncode (U - α • 1), frobeniusEncode
        (E.val * P * E.valᵀ)⟫_ℝ ≤ ξ} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h E => h E.val E.property.1 E.property.2,
      fun h E hE hEs => h ⟨E, hE, hEs⟩⟩
  rw [heq]
  exact isClosed_iInter fun E => isClosed_le
    ((continuous_frobeniusEncode.comp (continuous_id.sub continuous_const)).inner continuous_const)
    continuous_const

end ScalarPlusNuclear.Proofs
