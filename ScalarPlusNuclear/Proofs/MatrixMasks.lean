import ScalarPlusNuclear.Proofs.MatrixEuclideanOperators
import ScalarPlusNuclear.Proofs.KashinRestriction
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

private def euclideanMaskLinear {n : ℕ} (s : Finset (Fin n)) : Hilb ℝ n →ₗ[ℝ] Hilb ℝ n where
  toFun x := WithLp.toLp 2 (restrictCoordinates s x.ofLp)
  map_add' x y := by ext i; by_cases hi : i ∈ s <;> simp [restrictCoordinates, hi]
  map_smul' t x := by ext i; by_cases hi : i ∈ s <;> simp [restrictCoordinates, hi]

private theorem euclideanMaskLinear_norm_le {n : ℕ} (s : Finset (Fin n)) (x : Hilb ℝ n) :
    ‖euclideanMaskLinear s x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  change (if i ∈ s then x i else 0) ^ 2 ≤ (x i) ^ 2
  by_cases hi : i ∈ s <;> simp [hi, sq_nonneg]

def euclideanMask {n : ℕ} (s : Finset (Fin n)) : Hilb ℝ n →L[ℝ] Hilb ℝ n :=
  (euclideanMaskLinear s).mkContinuous 1 fun x => by simpa using euclideanMaskLinear_norm_le s x

@[simp] theorem euclideanMask_apply {n : ℕ} (s : Finset (Fin n)) (x : Hilb ℝ n) (i : Fin n) :
    euclideanMask s x i = if i ∈ s then x i else 0 := rfl

theorem euclideanMask_norm_le {n : ℕ} (s : Finset (Fin n)) :
    ‖euclideanMask s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact euclideanMaskLinear_norm_le s x

@[simp] theorem euclideanMask_idem {n : ℕ} (s : Finset (Fin n)) (x : Hilb ℝ n) :
    euclideanMask s (euclideanMask s x) = euclideanMask s x := by
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

def maskedSubmodule {n : ℕ} (s : Finset (Fin n)) (V : Submodule ℝ (Hilb ℝ n)) :
    Submodule ℝ (Hilb ℝ n) := V.map (euclideanMask s).toLinearMap

theorem maskedSubmodule_fixed {n : ℕ} (s : Finset (Fin n)) (V : Submodule ℝ (Hilb ℝ n))
    {x : Hilb ℝ n} (hx : x ∈ maskedSubmodule s V) : euclideanMask s x = x := by
  rcases Submodule.mem_map.mp hx with ⟨y, _, rfl⟩
  exact euclideanMask_idem s y

theorem sqrt_meanPair_euclidean {n : ℕ} (x : Hilb ℝ n) :
    Real.sqrt (meanPair x.ofLp x.ofLp) = ‖x‖ / Real.sqrt n := by
  rw [meanPair, Real.sqrt_div (Finset.sum_nonneg fun i _ => mul_self_nonneg (x.ofLp i))]
  congr 1
  simp_rw [← sq, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg x)]

def EuclideanKashin {n : ℕ} (c : ℝ) (V : Submodule ℝ (Hilb ℝ n)) : Prop :=
  ∀ x ∈ V, c * Real.sqrt (meanPair x.ofLp x.ofLp) ≤ meanL1 x.ofLp

theorem euclideanMask_lower {n : ℕ} (hn : 0 < n) (s : Finset (Fin n))
    (V : Submodule ℝ (Hilb ℝ n)) {c : ℝ} (hV : EuclideanKashin c V)
    (hs : Real.sqrt (((sᶜ).card : ℝ) / n) ≤ c / 2) {x : Hilb ℝ n} (hx : x ∈ V) :
    (c / 2) * ‖x‖ ≤ ‖euclideanMask s x‖ := by
  have h := (kashin_restrictCoordinates s x.ofLp (hV x hx) hs).trans
    (meanL1_le_sqrt_meanPair (restrictCoordinates s x.ofLp))
  change (c / 2) * Real.sqrt (meanPair x.ofLp x.ofLp) ≤
    Real.sqrt (meanPair (euclideanMask s x).ofLp (euclideanMask s x).ofLp) at h
  rw [sqrt_meanPair_euclidean, sqrt_meanPair_euclidean, ← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn))).mp h

/-- Inverse of restriction on its image, preceded by orthogonal projection. -/
theorem exists_maskedLift {n : ℕ} (hn : 0 < n) (s : Finset (Fin n))
    (V : Submodule ℝ (Hilb ℝ n)) {c : ℝ} (hc : 0 < c)
    (hV : EuclideanKashin c V) (hs : Real.sqrt (((sᶜ).card : ℝ) / n) ≤ c / 2) :
    ∃ L : Hilb ℝ n →L[ℝ] Hilb ℝ n, ‖L‖ ≤ 2 / c ∧
      (∀ x, L x ∈ V) ∧ (∀ x ∈ maskedSubmodule s V, euclideanMask s (L x) = x) := by
  let f := (euclideanMask s).toLinearMap.comp V.subtype
  have hfnorm (x : V) : (c / 2) * ‖(x : Hilb ℝ n)‖ ≤ ‖f x‖ :=
    euclideanMask_lower hn s V hV hs x.property
  have hfinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro x hx
    have hx' : f x = 0 := hx
    have h := hfnorm x
    rw [hx', norm_zero] at h
    have hzero : ‖(x : Hilb ℝ n)‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h (by positivity)) (norm_nonneg _)
    rw [Submodule.mem_bot]
    exact Subtype.ext (norm_eq_zero.mp hzero)
  let R := maskedSubmodule s V
  have hrange : LinearMap.range f = R := by
    dsimp only [f, R, maskedSubmodule]
    rw [LinearMap.range_comp, Submodule.range_subtype]
  let e : V ≃ₗ[ℝ] R := (LinearEquiv.ofInjective f hfinj).trans (LinearEquiv.ofEq _ _ hrange)
  have he (x : V) : (e x : Hilb ℝ n) = f x := rfl
  let L : Hilb ℝ n →ₗ[ℝ] Hilb ℝ n :=
    V.subtype.comp (e.symm.toLinearMap.comp (R.orthogonalProjectionOnto.toLinearMap))
  have hnorm (x : Hilb ℝ n) : ‖L x‖ ≤ (2 / c) * ‖x‖ := by
    let y := R.orthogonalProjectionOnto x
    have h := hfnorm (e.symm y)
    rw [← he, LinearEquiv.apply_symm_apply] at h
    have hy : ‖(e.symm y : Hilb ℝ n)‖ ≤ (2 / c) * ‖(y : Hilb ℝ n)‖ := by
      rw [← inv_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < c / 2), mul_comm]
      exact h
    exact hy.trans (mul_le_mul_of_nonneg_left (R.norm_starProjection_apply_le x) (by positivity))
  refine ⟨L.mkContinuous _ hnorm, ContinuousLinearMap.opNorm_le_bound _ (by positivity) hnorm,
    fun x => (e.symm (R.orthogonalProjectionOnto x)).property, ?_⟩
  intro x hx
  change f (e.symm (R.orthogonalProjectionOnto x)) = x
  rw [← he, LinearEquiv.apply_symm_apply]
  exact R.starProjection_eq_self_iff.mpr hx

end ScalarPlusNuclear.Proofs
