import ScalarPlusNuclear.Proofs.RieszWalsh
import ScalarPlusNuclear.Proofs.OrthogonalHaar
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section

open scoped BigOperators Matrix
open Matrix

namespace ScalarPlusNuclear.Proofs

private def permutationSign {k : ℕ} (ε : Fin k → Bool) (i : Fin k) : ℝ :=
  if ε i then 1 else -1

private theorem permutationSign_mul_self {k : ℕ} (ε : Fin k → Bool) (i : Fin k) :
    permutationSign ε i * permutationSign ε i = 1 := by
  cases h : ε i <;> simp [permutationSign, h]

private def signDiagonal {k : ℕ} (ε : Fin k → Bool) : Matrix (Fin k) (Fin k) ℝ :=
  diagonal (permutationSign ε)

private theorem star_signDiagonal {k : ℕ} (ε : Fin k → Bool) :
    star (signDiagonal ε) = signDiagonal ε := by
  ext i j
  by_cases h : i = j <;> simp [signDiagonal, Matrix.star_apply, h, eq_comm]

private theorem signDiagonal_mem_unitary {k : ℕ} (ε : Fin k → Bool) :
    signDiagonal ε ∈ unitary (Matrix (Fin k) (Fin k) ℝ) := by
  rw [Unitary.mem_iff, star_signDiagonal]
  simp [signDiagonal, diagonal_mul_diagonal, permutationSign_mul_self]

private theorem permMatrix_mem_unitary {k : ℕ} (p : Equiv.Perm (Fin k)) :
    p.permMatrix ℝ ∈ unitary (Matrix (Fin k) (Fin k) ℝ) := by
  rw [Unitary.mem_iff]
  change (p.permMatrix ℝ).conjTranspose * p.permMatrix ℝ = 1 ∧
    p.permMatrix ℝ * (p.permMatrix ℝ).conjTranspose = 1
  simp only [conjTranspose_permMatrix, ← permMatrix_mul, inv_mul_cancel,
    mul_inv_cancel, permMatrix_one, and_self]

/-- The signed permutation acting on the first coordinate block. -/
def signedPermutationMatrix {k : ℕ} (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) :
    Matrix (Fin k) (Fin k) ℝ :=
  signDiagonal ε * p.permMatrix ℝ

theorem signedPermutationMatrix_mem_unitary {k : ℕ} (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) :
    signedPermutationMatrix p ε ∈ unitary (Matrix (Fin k) (Fin k) ℝ) :=
  (unitary _).mul_mem (signDiagonal_mem_unitary ε) (permMatrix_mem_unitary p)

private theorem expect_perm_apply {k : ℕ} (f : Fin k → ℝ) (i : Fin k) :
    (𝔼 p : Equiv.Perm (Fin k), f (p i)) = (∑ j, f j) / (k : ℝ) := by
  let : Nonempty (Fin k) := ⟨i⟩
  have heq (j : Fin k) : (𝔼 p : Equiv.Perm (Fin k), f (p i)) =
      𝔼 p : Equiv.Perm (Fin k), f (p j) := by
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap j i))
    intro p
    change f (p i) = f (p (Equiv.swap j i j))
    rw [Equiv.swap_apply_left]
  calc
    (𝔼 p : Equiv.Perm (Fin k), f (p i)) =
        𝔼 j : Fin k, 𝔼 p : Equiv.Perm (Fin k), f (p j) := by
      simp only [← heq, Fintype.expect_const]
    _ = 𝔼 p : Equiv.Perm (Fin k), 𝔼 j : Fin k, f (p j) := Finset.expect_comm ..
    _ = (∑ j, f j) / (k : ℝ) := by
      have hp (p : Equiv.Perm (Fin k)) : (𝔼 j : Fin k, f (p j)) = 𝔼 j : Fin k, f j :=
        Fintype.expect_equiv p _ _ (fun _ => rfl)
      simp_rw [hp, Fintype.expect_const,
        Fintype.expect_eq_sum_div_card, Fintype.card_fin]

theorem signedPermutationMatrix_conj_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) (i j : Fin k) :
    (signedPermutationMatrix p ε * A * star (signedPermutationMatrix p ε)) i j =
      permutationSign ε i * permutationSign ε j * A (p i) (p j) := by
  rw [signedPermutationMatrix, star_mul, star_signDiagonal]
  have hp : star (p.permMatrix ℝ) = (p⁻¹).permMatrix ℝ := conjTranspose_permMatrix p
  rw [hp]
  simp only [mul_assoc]
  rw [signDiagonal, diagonal_mul]
  rw [← mul_assoc A, PEquiv.mul_toMatrix_toPEquiv,
    ← mul_assoc, PEquiv.toMatrix_toPEquiv_mul]
  rw [mul_diagonal]
  simp only [submatrix_apply, id_eq, Equiv.Perm.inv_def, Equiv.symm_symm]
  ring

/-- Averaging conjugation over signed permutations gives the scalar matrix with the same trace. -/
theorem expect_signedPermutationMatrix_conj_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin k) :
    (𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool,
      (signedPermutationMatrix p ε * A * star (signedPermutationMatrix p ε)) i j) =
      (if i = j then A.trace / (k : ℝ) else 0) := by
  simp_rw [signedPermutationMatrix_conj_apply, ← Finset.expect_mul]
  have hsign : (𝔼 ε : Fin k → Bool, permutationSign ε i * permutationSign ε j) =
      if i = j then 1 else 0 := expect_coordinateSign_mul i j
  rw [show (𝔼 p : Equiv.Perm (Fin k),
      (𝔼 ε : Fin k → Bool, permutationSign ε i * permutationSign ε j) * A (p i) (p j)) =
      𝔼 p : Equiv.Perm (Fin k), (if i = j then 1 else 0) * A (p i) (p j) by rw [hsign]]
  by_cases h : i = j
  · subst j
    simpa only [ite_true, one_mul, Matrix.trace, Matrix.diag_apply] using
      expect_perm_apply (fun j => A j j) i
  · simp [h]

private theorem star_reindexRingEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    star (reindexRingEquiv ℝ e A) = reindexRingEquiv ℝ e (star A) :=
  conjTranspose_reindex e e A

/-- Zero-pad a matrix on the second block, then transport its coordinates. -/
def matrixPadLeft {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (A : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  reindexRingEquiv ℝ e (fromBlocks A 0 0 0)

/-- A signed permutation on the first block, extended by the identity. -/
def signedPermutationFrame {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) : OrthogonalFrame n := by
  let S := signedPermutationMatrix p ε
  let B : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ := fromBlocks S 0 0 1
  refine ⟨reindexRingEquiv ℝ e B, ?_⟩
  obtain ⟨hl, hr⟩ := Unitary.mem_iff.mp (signedPermutationMatrix_mem_unitary p ε)
  change S.conjTranspose * S = 1 at hl
  change S * S.conjTranspose = 1 at hr
  have hB : B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1 := by
    simp only [B, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, hl, hr, fromBlocks_one, and_self]
  rw [Unitary.mem_iff, star_reindexRingEquiv, ← map_mul, ← map_mul, ← map_one (reindexRingEquiv ℝ e)]
  exact ⟨congrArg (reindexRingEquiv ℝ e) hB.1, congrArg (reindexRingEquiv ℝ e) hB.2⟩

theorem signedPermutationFrame_conj_matrixPadLeft {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (A : Matrix (Fin k) (Fin k) ℝ) (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) :
    (signedPermutationFrame e p ε).val * matrixPadLeft e A * star (signedPermutationFrame e p ε).val =
      matrixPadLeft e (signedPermutationMatrix p ε * A * star (signedPermutationMatrix p ε)) := by
  simp only [signedPermutationFrame, matrixPadLeft, star_reindexRingEquiv, ← map_mul]
  congr 1
  let S := signedPermutationMatrix p ε
  change fromBlocks S 0 0 (1 : Matrix (Fin r) (Fin r) ℝ) * fromBlocks A 0 0 0 *
      (fromBlocks S 0 0 (1 : Matrix (Fin r) (Fin r) ℝ)).conjTranspose =
    fromBlocks (S * A * S.conjTranspose) 0 0 0
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
    fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- Conjugating a matrix supported on the first block by uniformly averaged
signed permutations on that block replaces it by its trace per coordinate on
the first block and zero on the second block. -/
theorem expect_signedPermutationFrame_conj_apply {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin n) :
    (𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool,
      ((signedPermutationFrame e p ε).val * matrixPadLeft e A *
        star (signedPermutationFrame e p ε).val) i j) =
      matrixPadLeft e ((A.trace / (k : ℝ)) • 1) i j := by
  simp_rw [signedPermutationFrame_conj_matrixPadLeft, matrixPadLeft, coe_reindexRingEquiv,
    reindex_apply, submatrix_apply]
  cases hi : e.symm i <;> cases hj : e.symm j
  <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, Fintype.expect_const]
  rw [expect_signedPermutationMatrix_conj_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem expect_signedPermutationFrame_conj {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    (𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool,
      (signedPermutationFrame e p ε).val * matrixPadLeft e A *
        star (signedPermutationFrame e p ε).val) =
      matrixPadLeft e ((A.trace / (k : ℝ)) • 1) := by
  ext i j
  let f := Matrix.entryLinearMap ℚ≥0 ℝ i j
  change f (𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool,
    (signedPermutationFrame e p ε).val * matrixPadLeft e A *
      star (signedPermutationFrame e p ε).val) =
    f (matrixPadLeft e ((A.trace / (k : ℝ)) • 1))
  simp_rw [map_expect f]
  exact expect_signedPermutationFrame_conj_apply e A i j

theorem matrixPadLeft_smul {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (c : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    matrixPadLeft e (c • A) = c • matrixPadLeft e A := by
  ext i j
  simp only [matrixPadLeft, coe_reindexRingEquiv, Matrix.smul_apply, reindex_apply, submatrix_apply]
  cases e.symm i <;> cases e.symm j <;> simp

theorem trace_matrixPadLeft {k r n : ℕ} (e : Fin k ⊕ Fin r ≃ Fin n)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    (matrixPadLeft e A).trace = A.trace := by
  simp only [matrixPadLeft, coe_reindexRingEquiv, Matrix.trace, Matrix.diag_apply, reindex_apply,
    submatrix_apply]
  rw [e.symm.sum_comp (fun i => fromBlocks A 0 0 (0 : Matrix (Fin r) (Fin r) ℝ) i i),
    Fintype.sum_sum_type]
  simp

end ScalarPlusNuclear.Proofs
