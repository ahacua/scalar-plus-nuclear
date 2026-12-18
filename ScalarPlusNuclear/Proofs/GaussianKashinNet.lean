import ScalarPlusNuclear.Proofs.GaussianRowProjection
import ScalarPlusNuclear.Proofs.KashinRestriction

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

/-- The Gaussian array as a continuous linear map in its column argument. -/
def gaussianMatrixApply {n m : ℕ} (A : EuclideanSpace ℝ (Fin n × Fin m)) :
    Hilb ℝ m →L[ℝ] Hilb ℝ n :=
  ∑ p : Fin n × Fin m, (EuclideanSpace.proj p.2).smulRight (A p • unitVec ℝ p.1)

theorem gaussianMatrixApply_eq_rowDot {n m : ℕ} (A : EuclideanSpace ℝ (Fin n × Fin m))
    (u : Hilb ℝ m) : gaussianMatrixApply A u = gaussianRowDotMap u A := by
  simp only [gaussianMatrixApply, gaussianRowDotMap, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (u p.2 * A p) • unitVec ℝ p.1 = (A p * u p.2) • unitVec ℝ p.1
  rw [mul_comm]

theorem opNorm_le_two_of_net {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (s : Finset E)
    (hn : ∀ x, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1 / 2)
    {C : ℝ} (hC : 0 ≤ C) (hs : ∀ y ∈ s, ‖T y‖ ≤ C) :
    ‖T‖ ≤ 2 * C := by
  suffices h : ‖T‖ ≤ C + ‖T‖ / 2 by linarith
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hn x hx
  have hd : ‖x - y‖ ≤ 1 / 2 := by rwa [dist_eq_norm] at hxy
  have hTd : ‖T (x-y)‖ ≤ ‖T‖ / 2 := by
    have h := (T.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg T))
    simpa only [mul_one_div] using h
  calc
    ‖T x‖ = ‖T y + T (x - y)‖ := by rw [← map_add]; congr 1; abel_nf
    _ ≤ ‖T y‖ + ‖T (x - y)‖ := norm_add_le _ _
    _ ≤ C + ‖T‖ / 2 := add_le_add (hs y hy) hTd

theorem sqrt_meanPair_eq_norm_div {n : ℕ} (x : Hilb ℝ n) :
    Real.sqrt (meanPair (WithLp.ofLp x) (WithLp.ofLp x)) = ‖x‖ / Real.sqrt n := by
  unfold meanPair
  simp_rw [← sq]
  rw [← EuclideanSpace.real_norm_sq_eq x, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg x)]

/-- A lower bound for mean absolute values on a net extends to the sphere
under an operator-norm bound. -/
theorem kashin_of_meanL1_net {n m : ℕ} (hn : 0 < n) (T : Hilb ℝ m →L[ℝ] Hilb ℝ n)
    (s : Finset (Hilb ℝ m)) {t C : ℝ} (ht : 0 < t) (hC : 0 < C)
    (hT : ‖T‖ ≤ C * Real.sqrt n)
    (hnet : ∀ x, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ t / (2 * C))
    (hs : ∀ y ∈ s, t ≤ meanL1 (WithLp.ofLp (T y))) :
    (∀ x, t / 2 * ‖x‖ ≤ meanL1 (WithLp.ofLp (T x))) ∧
      (∀ x, t / (2 * C) * Real.sqrt (meanPair (WithLp.ofLp (T x)) (WithLp.ofLp (T x))) ≤
        meanL1 (WithLp.ofLp (T x))) := by
  have hn₀ : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hnorm (x) : ‖T x‖ / Real.sqrt n ≤ C * ‖x‖ := by
    apply (div_le_iff₀ hn₀).2
    nlinarith only [T.le_opNorm x,
      mul_le_mul_of_nonneg_right hT (norm_nonneg x)]
  let L : Hilb ℝ m →ₗ[ℝ] Coordinates n :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap.comp T.toLinearMap
  let p : Seminorm ℝ (Hilb ℝ m) := (meanL1Seminorm n).comp L
  have hp (x) : p x = meanL1 (WithLp.ofLp (T x)) := rfl
  have hp_le (x) : p x ≤ C * ‖x‖ := by
    rw [hp]
    exact (meanL1_le_sqrt_meanPair _).trans ((sqrt_meanPair_eq_norm_div (T x)).trans_le (hnorm x))
  have hu (x) (hx : ‖x‖ = 1) : t / 2 ≤ p x := by
    obtain ⟨y,hy,hxy⟩ := hnet x hx
    rw [dist_comm, dist_eq_norm] at hxy
    have hsub : C * ‖y-x‖ ≤ t / 2 := (mul_le_mul_of_nonneg_left hxy hC.le).trans_eq (by field_simp)
    have hle : p y ≤ p x + p (y-x) := by
      have hh := map_add_le_add p x (y-x)
      rw [show x + (y-x) = y by abel] at hh
      exact hh
    linarith only [hle, hp_le (y-x), hsub, (hp y).symm ▸ hs y hy]
  have hall (x) : t / 2 * ‖x‖ ≤ p x := by
    by_cases hx : x = 0
    · simp [hx]
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h₁ : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp), inv_mul_cancel₀ hxp.ne']
    have h₂ := hu (‖x‖⁻¹ • x) h₁
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp), ← div_eq_inv_mul] at h₂
    exact (le_div_iff₀ hxp).1 h₂
  refine ⟨fun x => (hall x).trans_eq (hp x), fun x => ?_⟩
  rw [sqrt_meanPair_eq_norm_div, ← hp]
  calc
    _ ≤ (t / (2 * C)) * (C * ‖x‖) := mul_le_mul_of_nonneg_left (hnorm x) (by positivity)
    _ = t / 2 * ‖x‖ := by field_simp
    _ ≤ _ := hall x

end ScalarPlusNuclear.Proofs
