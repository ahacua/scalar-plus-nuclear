import ScalarPlusNuclear.Proofs.SparseGramComparison
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Probability.Distributions.Gaussian.Multivariate

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace ScalarPlusNuclear.Proofs

def frobeniusDecode {n m : ℕ} (A : EuclideanMatrix n m) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j => A (i, j)

@[simp] theorem frobeniusDecode_encode {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusDecode (frobeniusEncode A) = A := rfl

@[simp] theorem frobeniusEncode_decode {n m : ℕ} (A : EuclideanMatrix n m) :
    frobeniusEncode (frobeniusDecode A) = A := by ext ⟨i, j⟩; rfl

theorem continuous_frobeniusDecode {n m : ℕ} :
    Continuous (frobeniusDecode (n := n) (m := m)) := by
  exact continuous_pi fun i => continuous_pi fun j => (EuclideanSpace.proj (i, j)).continuous

theorem frobeniusEncode_norm_mul_left_le {n k m : ℕ}
    (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) :
    ‖frobeniusEncode (A * B)‖ ≤ ‖A‖ * ‖frobeniusEncode B‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [euclideanMatrix_norm_sq_columns, mul_pow, euclideanMatrix_norm_sq_columns (frobeniusEncode B),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (euclideanColumn (frobeniusEncode B) j)) 2

theorem frobeniusEncode_norm_mul_right_le {n k m : ℕ}
    (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) :
    ‖frobeniusEncode (A * B)‖ ≤ ‖B‖ * ‖frobeniusEncode A‖ := by
  rw [← frobeniusEncode_norm_transpose (A * B), Matrix.transpose_mul]
  simpa only [frobeniusEncode_norm_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial B,
    Matrix.l2_opNorm_conjTranspose] using frobeniusEncode_norm_mul_left_le Bᵀ Aᵀ

theorem inner_frobeniusEncode_eq_trace {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    ⟪frobeniusEncode A, frobeniusEncode B⟫_ℝ = Matrix.trace (Aᵀ * B) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem inner_frobeniusEncode_mul_transpose {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin k) ℝ) (H : Matrix (Fin m) (Fin k) ℝ) :
    ⟪frobeniusEncode A, frobeniusEncode (G * Hᵀ)⟫_ℝ =
      ⟪frobeniusEncode (A * H), frobeniusEncode G⟫_ℝ := by
  rw [inner_frobeniusEncode_eq_trace, inner_frobeniusEncode_eq_trace, Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm (Aᵀ * G) Hᵀ, ← Matrix.mul_assoc]

theorem inner_frobeniusEncode_transpose_swap {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪frobeniusEncode A, frobeniusEncode Bᵀ⟫_ℝ =
      ⟪frobeniusEncode Aᵀ, frobeniusEncode B⟫_ℝ := by
  rw [inner_frobeniusEncode_eq_trace, inner_frobeniusEncode_eq_trace,
    Matrix.transpose_transpose, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]

theorem inner_wishart_polarization {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ = A) (G H : Matrix (Fin n) (Fin k) ℝ) :
    ⟪frobeniusEncode A, frobeniusEncode (G * Hᵀ + H * Gᵀ)⟫_ℝ =
      (2 : ℝ) * ⟪frobeniusEncode (A * H), frobeniusEncode G⟫_ℝ := by
  rw [frobeniusEncode_add, inner_add_right, inner_frobeniusEncode_mul_transpose,
    ← Matrix.transpose_transpose (H * Gᵀ), inner_frobeniusEncode_transpose_swap, hA,
    Matrix.transpose_mul, Matrix.transpose_transpose, inner_frobeniusEncode_mul_transpose, two_mul]

theorem wishart_diff_rotation {n k : ℕ} (x : EuclideanMatrix n k × EuclideanMatrix n k) :
    let y := ContinuousLinearMap.rotation (Real.pi / 4) x
    let G := frobeniusDecode x.1
    let H := frobeniusDecode x.2
    frobeniusDecode y.1 * (frobeniusDecode y.1)ᵀ -
      frobeniusDecode y.2 * (frobeniusDecode y.2)ᵀ = G * Hᵀ + H * Gᵀ := by
  intro y G H
  ext i j
  simp only [y, G, H, ContinuousLinearMap.rotation_apply, Real.cos_pi_div_four,
    Real.sin_pi_div_four, frobeniusDecode, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  calc
    _ = 2 * (Real.sqrt 2 / 2) ^ 2 * (x.1 (i, l) * x.2 (j, l) + x.2 (i, l) * x.1 (j, l)) := by
      ring
    _ = _ := by rw [h]; ring

end ScalarPlusNuclear.Proofs
