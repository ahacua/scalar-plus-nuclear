import ScalarPlusNuclear.Proofs.MatrixEuclideanOperators

noncomputable section

open scoped Matrix

namespace ScalarPlusNuclear.Proofs

/-- View a matrix as a Euclidean vector with its Frobenius norm. -/
def frobeniusEncode {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : EuclideanMatrix n m :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

theorem frobeniusEncode_sub {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusEncode (A - B) = frobeniusEncode A - frobeniusEncode B := rfl

theorem frobeniusEncode_add {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusEncode (A + B) = frobeniusEncode A + frobeniusEncode B := rfl

theorem frobeniusEncode_smul {n m : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusEncode (a • A) = a • frobeniusEncode A := rfl

@[simp] theorem frobeniusEncode_zero {n m : ℕ} :
    frobeniusEncode (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := rfl

theorem continuous_frobeniusEncode {n m : ℕ} :
    Continuous (frobeniusEncode (n := n) (m := m)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin m => ℝ)).comp ?_
  exact continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)

theorem frobeniusEncode_norm_sq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖frobeniusEncode A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [frobeniusEncode, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]

theorem frobeniusEncode_norm_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖frobeniusEncode Aᵀ‖ = ‖frobeniusEncode A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  simp only [frobeniusEncode_norm_sq, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem frobeniusEncode_norm_mul_transpose_le {n m k : ℕ}
    (Z : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin m) ℝ)
    (hA : ∀ x : Fin m → ℝ, ∑ i, (A *ᵥ x) i ^ 2 ≤ ∑ i, (Q *ᵥ x) i ^ 2) :
    ‖frobeniusEncode (Z * Aᵀ)‖ ≤ ‖frobeniusEncode (Z * Qᵀ)‖ := by
  have happly {l : ℕ} (B : Matrix (Fin l) (Fin m) ℝ) (i : Fin n) (j : Fin l) :
      (Z * Bᵀ) i j = (B *ᵥ Z i) j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ => mul_comm (Z i a) (B j a)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp_rw [frobeniusEncode_norm_sq, happly]
  exact Finset.sum_le_sum fun i _ => hA (Z i)

/-- On matrices with a common upper Gram bound, the map `E ↦ E P Eᵀ`
has its distance controlled by the Gaussian comparison map `E ↦ E P Qᵀ`. -/
theorem frobeniusEncode_gram_increment_le {n m k : ℕ}
    (E F : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin k) (Fin m) ℝ) (hP : Pᵀ = P)
    (hE : ∀ x : Fin m → ℝ, ∑ i, (E *ᵥ x) i ^ 2 ≤ ∑ i, (Q *ᵥ x) i ^ 2)
    (hF : ∀ x : Fin m → ℝ, ∑ i, (F *ᵥ x) i ^ 2 ≤ ∑ i, (Q *ᵥ x) i ^ 2) :
    ‖frobeniusEncode (E * P * Eᵀ) - frobeniusEncode (F * P * Fᵀ)‖ ≤
      2 * ‖frobeniusEncode ((E - F) * P * Qᵀ)‖ := by
  let Z := (E - F) * P
  have heq : E * P * Eᵀ - F * P * Fᵀ = Z * Eᵀ + F * P * (E - F)ᵀ := by
    simp only [Z, Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
    abel
  have htail : ‖frobeniusEncode (F * P * (E - F)ᵀ)‖ ≤ ‖frobeniusEncode (Z * Qᵀ)‖ := by
    rw [← frobeniusEncode_norm_transpose (F * P * (E - F)ᵀ), Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hP, ← Matrix.mul_assoc]
    exact frobeniusEncode_norm_mul_transpose_le Z F Q hF
  rw [← frobeniusEncode_sub, heq, frobeniusEncode_add]
  exact (norm_add_le _ _).trans (by
    rw [two_mul]
    exact add_le_add (frobeniusEncode_norm_mul_transpose_le Z E Q hE) htail)

end ScalarPlusNuclear.Proofs
