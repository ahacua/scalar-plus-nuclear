import ScalarPlusNuclear.Proofs.WishartMatrixAlgebra
import ScalarPlusNuclear.Proofs.GaussianSupportPositivePart

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace ScalarPlusNuclear.Proofs

/-- Conditional Gaussian comparison for the polarized Wishart matrix with its
second Gaussian factor held fixed. -/
theorem integral_wishart_polarized_compare {ι : Type} [Fintype ι] {n m k : ℕ}
    [Nonempty (Fin n × Fin k)] (E : ι → Matrix (Fin n) (Fin m) ℝ)
    (P Q : Matrix (Fin m) (Fin m) ℝ) (hP : Pᵀ = P)
    (hE : ∀ (i : ι) (x : Fin m → ℝ), ∑ j, (E i *ᵥ x) j ^ 2 ≤ ∑ j, (Q *ᵥ x) j ^ 2)
    (H : Matrix (Fin n) (Fin k) ℝ) (a : ℝ) :
    let A (i : ι) := E i * P * (E i)ᵀ
    (∫ G, finiteSupportPositivePart (fun i => frobeniusEncode (A i)) a
      (frobeniusEncode (frobeniusDecode G * Hᵀ + H * (frobeniusDecode G)ᵀ))
        ∂stdGaussian (EuclideanMatrix n k)) ≤
      ∫ Y, finiteSupportPositivePart (fun i => (4 * ‖H‖) • frobeniusEncode (E i))
        a (frobeniusEncode (frobeniusDecode Y * (Q * P))) ∂stdGaussian (EuclideanMatrix n m) := by
  intro A
  let u (i : ι) := (2 : ℝ) • frobeniusEncode (A i * H)
  let v (i : ι) := (4 * ‖H‖) • frobeniusEncode (E i * P * Qᵀ)
  have hcontrol (B C : Matrix (Fin n) (Fin m) ℝ)
      (hB : ∀ x : Fin m → ℝ, ∑ j, (B *ᵥ x) j ^ 2 ≤ ∑ j, (Q *ᵥ x) j ^ 2)
      (hC : ∀ x : Fin m → ℝ, ∑ j, (C *ᵥ x) j ^ 2 ≤ ∑ j, (Q *ᵥ x) j ^ 2) :
      ‖(2 : ℝ) • frobeniusEncode (B * P * Bᵀ * H) - (2 : ℝ) • frobeniusEncode (C * P * Cᵀ * H)‖ ≤
        ‖(4 * ‖H‖) • frobeniusEncode (B * P * Qᵀ) -
          (4 * ‖H‖) • frobeniusEncode (C * P * Qᵀ)‖ := by
    rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_of_nonneg (by positivity : 0 ≤ 4 * ‖H‖), ← frobeniusEncode_sub,
      ← Matrix.sub_mul, ← frobeniusEncode_sub, ← Matrix.sub_mul, ← Matrix.sub_mul]
    have h₁ := frobeniusEncode_norm_mul_right_le (B * P * Bᵀ - C * P * Cᵀ) H
    have h₂ := frobeniusEncode_gram_increment_le B C P Q hP hB hC
    rw [← frobeniusEncode_sub] at h₂
    calc
      _ ≤ 2 * (‖H‖ * ‖frobeniusEncode (B * P * Bᵀ - C * P * Cᵀ)‖) := by gcongr
      _ ≤ 2 * (‖H‖ * (2 * ‖frobeniusEncode ((B - C) * P * Qᵀ)‖)) := by gcongr
      _ = _ := by ring
  have hinc (i j : ι) : ‖u i - u j‖ ≤ ‖v i - v j‖ := hcontrol (E i) (E j) (hE i) (hE j)
  have hzero (i : ι) : ‖u i‖ ≤ ‖v i‖ := by
    simpa [A, u, v] using hcontrol (E i) 0 (hE i)
      (fun x => by simp; positivity)
  have hleft (G : EuclideanMatrix n k) :
      finiteSupportPositivePart (fun i => frobeniusEncode (A i)) a
        (frobeniusEncode (frobeniusDecode G * Hᵀ + H * (frobeniusDecode G)ᵀ)) =
      finiteSupportPositivePart u a G := by
    have hp (i : ι) : ⟪frobeniusEncode (A i),
        frobeniusEncode (frobeniusDecode G * Hᵀ + H * (frobeniusDecode G)ᵀ)⟫_ℝ = ⟪u i, G⟫_ℝ := by
      have hAi : (A i)ᵀ = A i := by simp [A, Matrix.transpose_mul, hP, Matrix.mul_assoc]
      rw [inner_wishart_polarization _ hAi, frobeniusEncode_decode]
      simp [u, real_inner_smul_left]
    apply le_antisymm <;> apply finiteSupportPositivePart_le
    · exact finiteSupportPositivePart_nonneg _ _ _
    · intro i
      rw [hp i]
      exact inner_sub_le_finiteSupportPositivePart u a G i
    · exact finiteSupportPositivePart_nonneg _ _ _
    · intro i
      rw [← hp i]
      exact inner_sub_le_finiteSupportPositivePart (fun i => frobeniusEncode (A i)) a _ i
  have hright (Y : EuclideanMatrix n m) :
      finiteSupportPositivePart (fun i => (4 * ‖H‖) • frobeniusEncode (E i))
        a (frobeniusEncode (frobeniusDecode Y * (Q * P))) = finiteSupportPositivePart v a Y := by
    have hp (i : ι) : ⟪(4 * ‖H‖) • frobeniusEncode (E i), frobeniusEncode (frobeniusDecode Y * (Q * P))⟫_ℝ =
        ⟪v i, Y⟫_ℝ := by
      rw [real_inner_smul_left, ← Matrix.mul_assoc, ← hP,
        inner_frobeniusEncode_mul_transpose, ← Matrix.transpose_transpose Q,
        inner_frobeniusEncode_mul_transpose, frobeniusEncode_decode]
      simp [v, real_inner_smul_left]
    apply le_antisymm <;> apply finiteSupportPositivePart_le
    · exact finiteSupportPositivePart_nonneg _ _ _
    · intro i
      rw [hp i]
      exact inner_sub_le_finiteSupportPositivePart v a Y i
    · exact finiteSupportPositivePart_nonneg _ _ _
    · intro i
      rw [← hp i]
      exact inner_sub_le_finiteSupportPositivePart
        (fun i => (4 * ‖H‖) • frobeniusEncode (E i)) a _ i
  simp_rw [hleft, hright]
  exact stdGaussian_integral_finiteSupportPositivePart_le u v a hzero hinc

end ScalarPlusNuclear.Proofs
