import ScalarPlusNuclear.Proofs.Blocks
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

private def coordinateScale {d : ℕ} (a : Fin d → ℝ) : Hilb ℝ d →ₗ[ℝ] Hilb ℝ d where
  toFun x := WithLp.toLp 2 fun i => a i * x i
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' c x := by
    ext i
    change a i * (c * x i) = c * (a i * x i)
    ring

private theorem inv_sqrt_sub_one_bound {s : ℝ} (hs : 1 / 2 ≤ s) :
    |(Real.sqrt s)⁻¹ - 1| ≤ 2 * |s - 1| := by
  have hp : 0 < Real.sqrt s := Real.sqrt_pos.2 (by linarith)
  have hb : 1 / 2 ≤ Real.sqrt s := by
    by_contra! h
    nlinarith [Real.sq_sqrt (show 0 ≤ s by linarith)]
  have heq : (Real.sqrt s)⁻¹ - 1 = (1 - s) / (Real.sqrt s * (1 + Real.sqrt s)) := by
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ s by linarith)]
  have hden : 0 < Real.sqrt s * (1 + Real.sqrt s) := by positivity
  rw [heq, abs_div, abs_of_pos hden, abs_sub_comm 1 s, div_le_iff₀ hden]
  calc
    |s - 1| = |s - 1| * 1 := (mul_one _).symm
    _ ≤ |s - 1| * (2 * (Real.sqrt s * (1 + Real.sqrt s))) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      nlinarith
    _ = _ := by ring

/-- A frame with Gram operator close to the identity admits exact isometric correction.
The correcting operator depends only on the Gram operator. -/
theorem exists_gram_correction {d : ℕ} (G : Hilb ℝ d →L[ℝ] Hilb ℝ d)
    (hG : G.toLinearMap.IsSymmetric) (hne : ‖G - 1‖ ≤ 1 / 2) :
    ∃ C : Hilb ℝ d →ₗ[ℝ] Hilb ℝ d,
      C.IsSymmetric ∧ (∀ x y, ⟪C x, G (C y)⟫_ℝ = ⟪x, y⟫_ℝ) ∧
      ∀ x, ‖C x - x‖ ≤ 2 * ‖G - 1‖ * ‖x‖ := by
  let hdim : Module.finrank ℝ (Hilb ℝ d) = d := by simp [Hilb]
  let b := hG.eigenvectorBasis hdim
  let s := hG.eigenvalues hdim
  have hs (i : Fin d) : |s i - 1| ≤ ‖G - 1‖ := by
    have h := (G - 1).le_opNorm (b i)
    have hb := b.orthonormal.norm_eq_one i
    have he : G (b i) = s i • b i := hG.apply_eigenvectorBasis hdim i
    change ‖G (b i) - b i‖ ≤ ‖G - 1‖ * ‖b i‖ at h
    have hdiff : G (b i) - b i = (s i - 1) • b i := by rw [sub_smul, one_smul, he]
    rw [hdiff, norm_smul, Real.norm_eq_abs, hb, mul_one, mul_one] at h
    exact h
  have hp (i : Fin d) : 1 / 2 ≤ s i := by
    have h := (abs_le.mp ((hs i).trans hne)).1
    linarith
  let a (i : Fin d) := (Real.sqrt (s i))⁻¹
  let C := b.repr.symm.toLinearEquiv.toLinearMap.comp
    ((coordinateScale a).comp b.repr.toLinearEquiv.toLinearMap)
  have hrepr (x : Hilb ℝ d) (i : Fin d) : b.repr (C x) i = a i * b.repr x i := by
    change b.repr (b.repr.symm (coordinateScale a (b.repr x))) i = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hGrep (x : Hilb ℝ d) (i : Fin d) : b.repr (G x) i = s i * b.repr x i :=
    hG.eigenvectorBasis_apply_self_apply hdim x i
  refine ⟨C, ?_, ?_, ?_⟩
  · intro x y
    rw [← b.repr.inner_map_map (C x) y, ← b.repr.inner_map_map x (C y)]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, hrepr]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro x y
    rw [← b.repr.inner_map_map (C x) (G (C y)), ← b.repr.inner_map_map x y]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    apply Finset.sum_congr rfl
    intro i _
    rw [hGrep, hrepr, hrepr]
    have hp' : 0 < s i := by linarith [hp i]
    have ha : a i * (s i * a i) = 1 := by
      dsimp only [a]
      field_simp
      nlinarith [Real.sq_sqrt hp'.le]
    calc
      _ = (a i * (s i * a i)) * (b.repr y i * b.repr x i) := by ring
      _ = _ := by rw [ha, one_mul]
  · intro x
    rw [← b.repr.norm_map (C x - x), ← b.repr.norm_map x, EuclideanSpace.norm_eq,
      EuclideanSpace.norm_eq]
    have hs₂ : ∀ i, ‖b.repr (C x - x) i‖ ≤ (2 * ‖G - 1‖) * ‖b.repr x i‖ := by
      intro i
      rw [map_sub, PiLp.sub_apply, hrepr, ← sub_one_mul, norm_mul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (inv_sqrt_sub_one_bound (hp i)).trans (mul_le_mul_of_nonneg_left (hs i) (by norm_num))
    calc
      _ ≤ Real.sqrt (∑ i, ((2 * ‖G - 1‖) * ‖b.repr x i‖) ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hs₂ i) 2
      _ = _ := by
        have hsum : (∑ i, ((2 * ‖G - 1‖) * ‖b.repr x i‖) ^ 2) =
            (2 * ‖G - 1‖) ^ 2 * ∑ i, ‖b.repr x i‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_pow _ _ _
        rw [hsum, Real.sqrt_mul (sq_nonneg (2 * ‖G - 1‖)),
          Real.sqrt_sq (show 0 ≤ 2 * ‖G - 1‖ by positivity)]

end ScalarPlusNuclear.Proofs
