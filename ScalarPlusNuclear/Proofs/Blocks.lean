import ScalarPlusNuclear.Construction
import Mathlib.Tactic

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

theorem meanPair_nonneg {N : ℕ} (z : Coordinates N) : 0 ≤ meanPair z z := by
  exact div_nonneg (Finset.sum_nonneg fun t _ => mul_self_nonneg (z t)) (Nat.cast_nonneg N)

theorem meanPair_sq_le {N : ℕ} (x y : Coordinates N) :
    meanPair x y ^ 2 ≤ meanPair x x * meanPair y y := by
  unfold meanPair
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simp only [sq] at h
  simpa only [div_pow, div_mul_div_comm, ← sq] using
    (div_le_div_of_nonneg_right h (sq_nonneg (N : ℝ)))

theorem euclidean_sum_unitVec {d : ℕ} (h : Hilb ℝ d) :
    (∑ a : Fin d, h a • unitVec ℝ a) = h := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVec]
    using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr h

theorem inner_row {d : ℕ} (b : ACBlock d) (h : Hilb ℝ d) (t : Fin b.N) :
    ⟪h, b.row t⟫_ℝ = b.I h t := by
  rw [ACBlock.row, inner_sum]
  simp_rw [real_inner_smul_right, unitVec, EuclideanSpace.inner_single_right, one_mul]
  have heq := congrArg (fun x => b.I x t) (euclidean_sum_unitVec h)
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at heq
  nth_rw 1 [← heq]
  apply Finset.sum_congr rfl
  intro a _
  simp [unitVec, mul_comm]

theorem inner_adjoint {d : ℕ} (b : ACBlock d) (h : Hilb ℝ d) (z : Coordinates b.N) :
    ⟪h, b.adjoint z⟫_ℝ = meanPair (b.I h) z := by
  rw [ACBlock.adjoint, real_inner_smul_right, inner_sum, meanPair, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [real_inner_smul_right, inner_row, mul_comm]

theorem adjoint_le_sqrt_meanPair {d : ℕ} (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) (z : Coordinates b.N) :
    ‖b.adjoint z‖ ≤ Real.sqrt (meanPair z z) := by
  by_cases hz : b.adjoint z = 0
  · simp [hz, Real.sqrt_nonneg]
  · have hn := norm_pos_iff.mpr hz
    have h := meanPair_sq_le (b.I (b.adjoint z)) z
    rw [← inner_adjoint, real_inner_self_eq_norm_sq, hb.1] at h
    have hs : ‖b.adjoint z‖ ^ 2 ≤ meanPair z z := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
      calc
        ‖b.adjoint z‖ ^ 2 * ‖b.adjoint z‖ ^ 2 = (‖b.adjoint z‖ ^ 2) ^ 2 := by ring
        _ ≤ _ := h
    exact Real.le_sqrt_of_sq_le hs

theorem adjoint_le_meanL1_div {d : ℕ} (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) (hκ : 0 < κ) {z : Coordinates b.N} (hz : z ∈ b.V) :
    ‖b.adjoint z‖ ≤ meanL1 z / κ := by
  apply (adjoint_le_sqrt_meanPair b hb z).trans
  apply (le_div_iff₀ hκ).2
  rw [mul_comm]
  exact hb.2.2.2.2.2 z (Or.inl hz)

theorem adjoint_le_supNorm {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (z : Coordinates b.N) : ‖b.adjoint z‖ ≤ ‖z‖ := by
  apply (adjoint_le_sqrt_meanPair b hb z).trans
  rw [← Real.sqrt_sq (norm_nonneg z)]
  apply Real.sqrt_le_sqrt
  rw [meanPair, div_le_iff₀ (Nat.cast_pos.mpr b.positive), mul_comm]
  calc
    (∑ t, z t * z t) ≤ ∑ _ : Fin b.N, ‖z‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro t _
      calc
        z t * z t = |z t| ^ 2 := by rw [sq_abs, sq]
        _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z t) 2
    _ = _ := by simp

def blockAdjointLinear {d : ℕ} (b : ACBlock d) : Coordinates b.N →ₗ[ℝ] Hilb ℝ d where
  toFun := b.adjoint
  map_add' x y := by
    simp only [ACBlock.adjoint, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' a x := by
    simp only [ACBlock.adjoint, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      mul_smul, Finset.smul_sum]
    simp only [← mul_smul, mul_left_comm]

theorem block_adjoint_is_leftInverse {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (x : Hilb ℝ d) : b.adjoint (b.I x) = x := by
  have hnorm := adjoint_le_sqrt_meanPair b hb (b.I x)
  rw [hb.1, Real.sqrt_sq (norm_nonneg _)] at hnorm
  have hinner := inner_adjoint b x (b.I x)
  rw [hb.1] at hinner
  have hsub := norm_sub_sq_real x (b.adjoint (b.I x))
  rw [hinner] at hsub
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have : x - b.adjoint (b.I x) = 0 := norm_eq_zero.mp (by
    nlinarith [norm_nonneg (x - b.adjoint (b.I x))])
  exact (sub_eq_zero.mp this).symm

theorem block_adjoint_zero_on_W {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {w : Coordinates b.N} (hw : w ∈ b.W) : b.adjoint w = 0 := by
  have h := inner_adjoint b (b.adjoint w) w
  rw [real_inner_self_eq_norm_sq] at h
  have horth := hb.2.2.1 w hw (b.I (b.adjoint w)) (LinearMap.mem_range_self _ _)
  have hsym : meanPair (b.I (b.adjoint w)) w = meanPair w (b.I (b.adjoint w)) := by
    simp only [meanPair, mul_comm]
  rw [hsym, horth] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem block_sub_I_adjoint_mem_W {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {x : Coordinates b.N} (hx : x ∈ b.V) :
    x - b.I (b.adjoint x) ∈ b.W := by
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨h, rfl⟩ := hu
  have hadj : b.adjoint (w + b.I h) = h := by
    change blockAdjointLinear b (w + b.I h) = h
    rw [map_add]
    change b.adjoint w + b.adjoint (b.I h) = h
    rw [block_adjoint_zero_on_W b hb hw, block_adjoint_is_leftInverse b hb, zero_add]
  simpa only [hadj, add_sub_cancel_right] using hw

theorem meanL1_nonneg {N : ℕ} (y : Coordinates N) : 0 ≤ meanL1 y := by
  unfold meanL1
  positivity

def meanL1Seminorm (N : ℕ) : Seminorm ℝ (Coordinates N) :=
  Seminorm.of meanL1 (by
    intro x y
    unfold meanL1
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)) (by
    intro a x
    unfold meanL1
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, Real.norm_eq_abs]
    ring)

end ScalarPlusNuclear.Proofs
