import ScalarPlusNuclear.Proofs.SparseGramComparison
import ScalarPlusNuclear.Proofs.BallNetVolume
import Mathlib.Analysis.Matrix.Order

noncomputable section

open Matrix Metric Set
open scoped BigOperators InnerProductSpace Matrix MatrixOrder

namespace ScalarPlusNuclear.Proofs

private theorem trace_transpose_self {m n : ℕ} (E : Matrix (Fin n) (Fin m) ℝ) :
    (Eᵀ * E).trace = ‖frobeniusEncode E‖ ^ 2 := by
  rw [Matrix.trace, frobeniusEncode_norm_sq]
  simp only [diag_apply, mul_apply, transpose_apply, pow_two]
  exact Finset.sum_comm

private theorem frobeniusEncode_gram_norm {m n : ℕ} (E : Matrix (Fin n) (Fin m) ℝ) :
    ‖frobeniusEncode (Eᵀ * E)‖ ≤ ‖frobeniusEncode E‖ ^ 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).1
  rw [frobeniusEncode_norm_sq, frobeniusEncode_norm_sq E]
  simp only [mul_apply, transpose_apply]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, (∑ k : Fin n, E k i ^ 2) * (∑ k : Fin n, E k j ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => E k i) (fun k => E k j)
    _ = (∑ i : Fin m, ∑ k : Fin n, E k i ^ 2) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← pow_two]
    _ = _ := by rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))) (t := Finset.univ)]

private theorem dotProduct_mulVec_transpose_self {m n : ℕ} (E : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin m → ℝ) : x ⬝ᵥ ((Eᵀ * E) *ᵥ x) = ∑ i, (E *ᵥ x) i ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, pow_two]

private theorem abs_dotProduct_mulVec_le_frobenius {m : ℕ} (E : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) : |x ⬝ᵥ (E *ᵥ x)| ≤ ‖frobeniusEncode E‖ * ∑ i, x i ^ 2 := by
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => x i * x j
  have hR : ‖frobeniusEncode R‖ = ∑ i, x i ^ 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).1
    rw [frobeniusEncode_norm_sq]
    simp_rw [R, of_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← pow_two]
  have hp : x ⬝ᵥ (E *ᵥ x) = ⟪frobeniusEncode E, frobeniusEncode R⟫_ℝ := by
    simp only [dotProduct, mulVec, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
      star_trivial, Fintype.sum_prod_type, frobeniusEncode, Finset.mul_sum, R, of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hp, ← hR]
  exact abs_real_inner_le_norm _ _

private theorem gramCover_shift_quad {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (x : Fin m → ℝ) :
    x ⬝ᵥ ((D + r • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ x) =
      x ⬝ᵥ (D *ᵥ x) + r * ∑ i, x i ^ 2 := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul]
  simp [dotProduct, smul_eq_mul, pow_two]

/-- For a fixed column count the unit Frobenius ball admits finitely many
upper Gram bounds with uniformly bounded trace, independently of the row count. -/
theorem exists_finite_gram_cover {m : ℕ} (hm : 0 < m) :
    ∃ Q : Finset (Matrix (Fin m) (Fin m) ℝ),
      (∀ q ∈ Q, ‖frobeniusEncode q‖ ^ 2 ≤ 2) ∧
      ∀ (n : ℕ) (E : Matrix (Fin n) (Fin m) ℝ), ‖frobeniusEncode E‖ ≤ 1 →
        ∃ q ∈ Q, ∀ x : Fin m → ℝ,
          ∑ i, (E *ᵥ x) i ^ 2 ≤ ∑ j, (q *ᵥ x) j ^ 2 := by
  classical
  let r : ℝ := (m : ℝ)⁻¹
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr : 0 < r := inv_pos.mpr hm'
  let M (z : EuclideanMatrix m m) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => z (i,j)
  have hM (D : Matrix (Fin m) (Fin m) ℝ) : M (frobeniusEncode D) = D := by ext; rfl
  have hMf (z : EuclideanMatrix m m) : frobeniusEncode (M z) = z := by ext; rfl
  let U : Set (EuclideanMatrix m m) := {z | ‖z‖ ≤ 1 ∧ (M z).PosSemidef ∧ (M z).trace ≤ 1}
  have hU : U ⊆ closedBall (0 : EuclideanMatrix m m) 1 := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr hz.1
  obtain ⟨Z, hZ, hcover, _⟩ := exists_finite_ball_net U hU hr
  let D (z : EuclideanMatrix m m) := M z + r • (1 : Matrix (Fin m) (Fin m) ℝ)
  let q (z : EuclideanMatrix m m) : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt (D z)
  have hD (z : EuclideanMatrix m m) (hz : z ∈ U) : 0 ≤ D z := by
    apply Matrix.PosSemidef.nonneg
    have hd : (r • (1 : Matrix (Fin m) (Fin m) ℝ)) = Matrix.diagonal (fun _ => r) := by
      ext i j
      by_cases hij : i = j <;> simp [one_apply, hij]
    rw [show D z = M z + r • (1 : Matrix (Fin m) (Fin m) ℝ) from rfl, hd]
    exact hz.2.1.add (posSemidef_diagonal_iff.mpr fun _ => hr.le)
  have hq (z : EuclideanMatrix m m) (hz : z ∈ U) : (q z)ᵀ * q z = D z := by
    have hqAdj : IsSelfAdjoint (q z) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
    have ht : (q z)ᵀ = q z := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hqAdj.star_eq
    rw [ht]
    exact CFC.sqrt_mul_sqrt_self _ (hD z hz)
  refine ⟨Z.image q, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hQ
    rw [← trace_transpose_self, hq z (hZ hz)]
    change (M z + (m : ℝ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)).trace ≤ 2
    rw [trace_add, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hm'.ne']
    linarith [(hZ hz).2.2]
  · intro n E hE
    let A := Eᵀ * E
    have hA : frobeniusEncode A ∈ U := by
      change ‖frobeniusEncode A‖ ≤ 1 ∧ _
      have hE' : ‖frobeniusEncode E‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (frobeniusEncode E)]
      rw [hM]
      refine ⟨(frobeniusEncode_gram_norm E).trans hE', ?_, ?_⟩
      · change (Eᵀ * E).PosSemidef
        rw [← conjTranspose_eq_transpose_of_trivial]
        exact Matrix.posSemidef_conjTranspose_mul_self E
      · rw [show A = Eᵀ * E from rfl, trace_transpose_self]
        exact hE'
    obtain ⟨z, hz, hdist⟩ := hcover _ hA
    refine ⟨q z, Finset.mem_image_of_mem q hz, fun x => ?_⟩
    have hnorm : ‖frobeniusEncode (A - M z)‖ ≤ r := by
      rw [frobeniusEncode_sub, hMf, ← dist_eq_norm]
      exact hdist
    have hc := (le_abs_self (x ⬝ᵥ ((A - M z) *ᵥ x))).trans
      ((abs_dotProduct_mulVec_le_frobenius _ x).trans
        (mul_le_mul_of_nonneg_right hnorm (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    rw [sub_mulVec, dotProduct_sub] at hc
    rw [← dotProduct_mulVec_transpose_self, ← dotProduct_mulVec_transpose_self, hq z (hZ hz),
      gramCover_shift_quad]
    exact sub_le_iff_le_add'.mp hc

end ScalarPlusNuclear.Proofs
