import ScalarPlusNuclear.Proofs.ScalarReduction

noncomputable section

open scoped RealInnerProductSpace

namespace ScalarPlusNuclear.Proofs

private theorem unit_inner {d : ℕ} (i j : Fin d) :
    ⟪unitVec ℝ i, unitVec ℝ j⟫ = if i = j then 1 else 0 := by
  simpa only [EuclideanSpace.basisFun_apply, unitVec] using
    (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal i j)

private def pairFactor : ℝ := (Real.sqrt 2)⁻¹

private theorem pairFactor_pos : 0 < pairFactor := by unfold pairFactor; positivity

private theorem pairFactor_sq : pairFactor ^ 2 = 1 / 2 := by
  rw [pairFactor, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem pair_sums_sq_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) : ‖pairFactor • (x + y)‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h₁ : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_add_le x y)
  rw [norm_smul, Real.norm_of_nonneg pairFactor_pos.le, mul_pow, pairFactor_sq]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private theorem orthonormal_pairs {n m : ℕ} (l r : Fin n ↪ Fin m) (h : ∀ i j, l i ≠ r j) :
    let plus (i : Fin n) := pairFactor • (unitVec ℝ (l i) + unitVec ℝ (r i))
    let minus (i : Fin n) := pairFactor • (unitVec ℝ (l i) - unitVec ℝ (r i))
    Orthonormal ℝ plus ∧ Orthonormal ℝ minus ∧ ∀ i j, ⟪minus i, plus j⟫ = 0 := by
  have hl : ∀ i j, (l i = l j) ↔ i = j := fun _ _ => l.injective.eq_iff
  have hr : ∀ i j, (r i = r j) ↔ i = j := fun _ _ => r.injective.eq_iff
  have h' (i j : Fin n) : r i ≠ l j := Ne.symm (h j i)
  dsimp only
  refine ⟨orthonormal_iff_ite.mpr (fun i j => ?_), orthonormal_iff_ite.mpr (fun i j => ?_), ?_⟩
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      unit_inner, hl, hr, ite_eq_right (h i j), ite_eq_right (h' i j)]
    split <;> nlinarith [pairFactor_sq]
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      unit_inner, hl, hr, ite_eq_right (h i j), ite_eq_right (h' i j)]
    split <;> nlinarith [pairFactor_sq]
  · intro i j
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
      unit_inner, hl, hr, ite_eq_right (h i j), ite_eq_right (h' i j)]
    ring

private def isometryOfOrthonormal {n m : ℕ} (v : Fin n → Hilb ℝ m)
    (hv : Orthonormal ℝ v) : Hilb ℝ n →ₗᵢ[ℝ] Hilb ℝ m := by
  let F : Hilb ℝ n →L[ℝ] Hilb ℝ m := ∑ i, (EuclideanSpace.proj i).smulRight (v i)
  have hf (x : Hilb ℝ n) : F x = ∑ i, (x i) • v i := by
    simp [F, sum_apply]
  refine F.toLinearMap.isometryOfInner fun x y => ?_
  change ⟪F x, F y⟫ = ⟪x, y⟫
  calc
    _ = ∑ i, (x i) * (y i) := by
      rw [hf x, hf y]
      simp only [sum_inner, real_inner_smul_left, hv.inner_right_fintype]
    _ = _ := by rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]

private theorem isometryOfOrthonormal_apply {n m : ℕ} (v : Fin n → Hilb ℝ m)
    (hv : Orthonormal ℝ v) (x : Hilb ℝ n) :
    isometryOfOrthonormal v hv x = ∑ i, (x i) • v i := by
  change (∑ i, (EuclideanSpace.proj i).smulRight (v i)) x = _
  simp [sum_apply]

private theorem isometryOfOrthonormal_unitVec {n m : ℕ} (v : Fin n → Hilb ℝ m)
    (hv : Orthonormal ℝ v) (i : Fin n) :
    isometryOfOrthonormal v hv (unitVec ℝ i) = v i := by
  classical
  rw [isometryOfOrthonormal_apply]
  simp [unitVec, EuclideanSpace.single, ite_smul]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A matching of coordinate vectors bounds the pairwise differences of the
diagonal scalars by the graph estimate and their column errors. -/
theorem squared_differences_of_pairs {n m : ℕ} (J : Hilb ℝ m →ₗᵢ[ℝ] X)
    (T : X →L[ℝ] X) (a : Fin m → ℝ) (l r : Fin n ↪ Fin m)
    (hlr : ∀ i j, l i ≠ r j) {B₁ B₂ : ℝ}
    (hgraph : ∀ U : Hilb ℝ n →ₗᵢ[ℝ] Hilb ℝ m,
      columnNorm (fun i => Metric.infDist (T (J (U (unitVec ℝ i))))
        (Set.range (J.comp U))) ≤ B₁)
    (hverr : ∑ i : Fin n, (‖T (J (unitVec ℝ (l i))) - a (l i) • J (unitVec ℝ (l i))‖ ^ 2 +
      ‖T (J (unitVec ℝ (r i))) - a (r i) • J (unitVec ℝ (r i))‖ ^ 2) ≤ B₂ ^ 2)
    (hB₂ : 0 ≤ B₂) :
    (∑ i : Fin n, (a (l i) - a (r i)) ^ 2) ≤ (2 * (B₁ + B₂)) ^ 2 := by
  let plus (i : Fin n) := pairFactor • (unitVec ℝ (l i) + unitVec ℝ (r i))
  let minus (i : Fin n) := pairFactor • (unitVec ℝ (l i) - unitVec ℝ (r i))
  let y (i : Fin n) := pairFactor •
    (a (l i) • unitVec ℝ (l i) + a (r i) • unitVec ℝ (r i))
  obtain ⟨hp, hm, hmp⟩ := orthonormal_pairs l r hlr
  change ∀ i j, ⟪minus i, plus j⟫ = 0 at hmp
  let U := isometryOfOrthonormal plus hp
  let D := J.comp U
  let p (i : Fin n) := Metric.infDist (T (D (unitVec ℝ i))) (Set.range D)
  let q (i : Fin n) := ‖T (D (unitVec ℝ i)) - J (y i)‖
  let s (i : Fin n) := |a (l i) - a (r i)| / 2
  have hu (i : Fin n) : U (unitVec ℝ i) = plus i := isometryOfOrthonormal_unitVec plus hp i
  have hinner (i : Fin n) : ⟪minus i, y i⟫ = (a (l i) - a (r i)) / 2 := by
    simp only [minus, y, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_add_right, unit_inner, ite_true,
      ite_eq_right (hlr i i), ite_eq_right (Ne.symm (hlr i i))]
    calc
      _ = pairFactor ^ 2 * (a (l i) - a (r i)) := by ring
      _ = _ := by rw [pairFactor_sq]; ring
  have hdist (i : Fin n) : s i ≤ Metric.infDist (J (y i)) (Set.range D) := by
    refine (Metric.le_infDist (Set.range_nonempty D)).2 ?_
    rintro _ ⟨h, rfl⟩
    rw [dist_eq_norm]
    change s i ≤ ‖J (y i) - J (U h)‖
    rw [← map_sub, J.norm_map]
    have hz : ⟪minus i, U h⟫ = 0 := by
      change ⟪minus i, isometryOfOrthonormal plus hp h⟫ = 0
      simp only [isometryOfOrthonormal_apply, inner_sum, real_inner_smul_right, hmp, mul_zero,
        Finset.sum_const_zero]
    have hh := abs_real_inner_le_norm (minus i) (y i - U h)
    rw [inner_sub_right, hz, sub_zero, hinner, hm.1 i, one_mul, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hh
    exact hh
  have hmono : columnNorm s ≤ columnNorm (p + q) := by
    refine columnNorm_mono (fun _ => by dsimp [s]; positivity) fun i => ?_
    have hi := Metric.infDist_le_infDist_add_dist (x := J (y i)) (y := T (D (unitVec ℝ i)))
      (s := Set.range D)
    rw [dist_comm (J (y i)), dist_eq_norm] at hi
    exact (hdist i).trans hi
  have hq : columnNorm q ≤ B₂ := by
    unfold columnNorm
    refine (Real.sqrt_le_iff).2 ⟨hB₂, le_trans ?_ hverr⟩
    apply Finset.sum_le_sum
    intro i _
    have h := pair_sums_sq_le
      (T (J (unitVec ℝ (l i))) - a (l i) • J (unitVec ℝ (l i)))
      (T (J (unitVec ℝ (r i))) - a (r i) • J (unitVec ℝ (r i)))
    have heq : T (D (unitVec ℝ i)) - J (y i) =
      pairFactor • ((T (J (unitVec ℝ (l i))) - a (l i) • J (unitVec ℝ (l i))) +
        (T (J (unitVec ℝ (r i))) - a (r i) • J (unitVec ℝ (r i)))) := by
      change T (J (U (unitVec ℝ i))) - J (y i) = _
      simp only [hu, plus, y, map_smul, map_add, smul_sub, smul_add]
      abel
    simpa only [q, heq] using h
  have hs : columnNorm s ≤ B₁ + B₂ := by
    have hgp : columnNorm p ≤ B₁ := hgraph U
    linarith [hmono, columnNorm_add_le p q]
  have hh := ((Real.sqrt_le_iff).mp hs).2
  simp only [s, div_pow, sq_abs, ← Finset.sum_div] at hh
  nlinarith

end ScalarPlusNuclear.Proofs
