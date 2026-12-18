import ScalarPlusNuclear.Proofs.IsotropicGaussianRows
import ScalarPlusNuclear.Proofs.AdaptiveBlocks
import ScalarPlusNuclear.Proofs.Blocks

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

private def rowsLinearMap {d n : ℕ} (r : Fin n → Hilb ℝ d) :
    Hilb ℝ d →ₗ[ℝ] Coordinates n :=
  ∑ i, (EuclideanSpace.proj i).toLinearMap.smulRight (fun t => r t i)

private theorem rowsLinearMap_apply {d n : ℕ} (r : Fin n → Hilb ℝ d)
    (h : Hilb ℝ d) (t : Fin n) : rowsLinearMap r h t = ∑ i, h i * r t i := by
  simp [rowsLinearMap]

private theorem rowsLinearMap_unitVec {d n : ℕ} (r : Fin n → Hilb ℝ d)
    (i : Fin d) (t : Fin n) : rowsLinearMap r (unitVec ℝ i) t = r t i := by
  rw [rowsLinearMap_apply]
  simp [unitVec, EuclideanSpace.single, PiLp.single_apply, ite_mul]

private theorem rowsLinearMap_isometry {d n : ℕ} (r : Fin n → Hilb ℝ d)
    (hcov : ∀ i j : Fin d, (𝔼 t, r t i * r t j) = if i = j then 1 else 0)
    (x : Hilb ℝ d) : meanPair (rowsLinearMap r x) (rowsLinearMap r x) = ‖x‖ ^ 2 := by
  simp only [meanPair, rowsLinearMap_apply]
  rw [show (n : ℝ) = (Fintype.card (Fin n) : ℝ) by simp,
    ← Fintype.expect_eq_sum_div_card]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm]
  have hp (i j : Fin d) (t : Fin n) :
      x i * r t i * (x j * r t j) = (x i * x j) * (r t i * r t j) := by ring
  simp_rw [hp, ← Finset.mul_expect, hcov]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [mul_ite, pow_two]

/-- An arbitrarily long Gaussian row block with its exact normalized Euclidean
isometry and the row error required at step j of the adaptive construction. -/
theorem exists_isometric_block_rows (d : ℕ) (hd : 0 < d) (N₀ j : ℕ) :
    ∃ b : ACBlock d, N₀ < b.N ∧
      (∀ h, meanPair (b.I h) (b.I h) = ‖h‖ ^ 2) ∧ RowError b j := by
  let : NeZero d := ⟨hd.ne'⟩
  let ε : ℝ := (1 / 2) ^ j
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨n, r, hn, hcov, hrow⟩ := exists_isotropic_gaussian_rows d N₀ hε
  let b : ACBlock d := ⟨n, Nat.zero_lt_of_lt hn, ⊥, ⊥, rowsLinearMap r⟩
  have hr (t : Fin b.N) : b.row t = r t := by
    change (∑ i, rowsLinearMap r (unitVec ℝ i) t • unitVec ℝ i) = r t
    simp_rw [rowsLinearMap_unitVec]
    exact euclidean_sum_unitVec (r t)
  refine ⟨b, hn, rowsLinearMap_isometry r hcov, ?_⟩
  intro φ L hφ hhom
  have hφ₀ : φ 0 = 0 := by simpa using hhom 0 (by norm_num) 0
  have havg : b.rowAverage φ = 𝔼 t, φ (r t) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ACBlock.rowAverage]
    simp only [hr]
    rfl
  by_cases hL : L = 0
  · subst L
    have hzero (x : Hilb ℝ d) : φ x = 0 := by
      have h := hφ.dist_le_mul x 0
      simp only [hφ₀, NNReal.coe_zero, zero_mul] at h
      exact eq_of_dist_eq_zero (le_antisymm h dist_nonneg)
    simp [havg, hzero]
  · have hLpos : 0 < (L : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hL)
    let ψ (x : Hilb ℝ d) := φ x / (L : ℝ)
    have hψ : LipschitzWith 1 ψ := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq, show ψ x - ψ y =
        (φ x - φ y) / (L : ℝ) by dsimp [ψ]; ring, abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos,
        mul_comm, ← Real.dist_eq]
      exact hφ.dist_le_mul x y
    have h := hrow ψ hψ (by simp [ψ, hφ₀])
    rw [havg]
    dsimp only [ψ] at h
    rw [← Finset.expect_div, integral_div, ← sub_div, abs_div, abs_of_pos hLpos,
      div_lt_iff₀ hLpos, mul_comm] at h
    exact h.le

end ScalarPlusNuclear.Proofs
