import ScalarPlusNuclear.Proofs.ExactFiniteCoefficients
import ScalarPlusNuclear.Proofs.GaussianCotypeTransfer
import ScalarPlusNuclear.Proofs.GaussianContraction

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem piTwoBound_comp_contraction {A H B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (P : H →L[ℝ] B) {Q : A →L[ℝ] H} {C : ℝ}
    (hP : ‖P‖ ≤ 1) (hQ : PiTwoBound Q C) : PiTwoBound (P.comp Q) C := by
  refine ⟨hQ.1, fun d L hL => ?_⟩
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)).trans (hQ.2 d L hL)
  have h := P.le_of_opNorm_le hP (Q (L (unitVec ℝ i)))
  rw [one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem realAdjoint_norm_le {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (U : A →L[ℝ] B) : ‖realAdjoint U‖ ≤ ‖U‖ := by
  refine (realAdjoint U).opNorm_le_bound (norm_nonneg _) fun f => ?_
  exact (f.opNorm_comp_le U).trans_eq (mul_comm _ _)

theorem realAdjoint_comp_map {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (V : B →L[ℝ] C) (U : A →L[ℝ] B) : realAdjoint (V.comp U) = (realAdjoint U).comp (realAdjoint V) := by
  ext f x
  rfl

private theorem gaussianColumnMap_comp {d m : ℕ} (x : Fin d → Y)
    (M : Hilb ℝ m →L[ℝ] Hilb ℝ d) :
    gaussianColumnMap (fun i => gaussianColumnMap x (M (unitVec ℝ i))) =
      (gaussianColumnMap x).comp M := by
  ext z
  rw [gaussianColumnMap_apply]
  change ∑ i, z i • gaussianColumnMap x (M (unitVec ℝ i)) = gaussianColumnMap x (M z)
  conv_rhs => rw [← euclidean_sum_unitVec z]
  simp only [map_sum, map_smul]

/-- A 2-summing adjoint controls the testing of the Hilbert columns against
vectors from a Gaussian-cotype-two dual space. -/
theorem gaussian_range_testing {d : ℕ} (V : Hilb ℝ d →L[ℝ] Y) {D C : ℝ}
    (hD : 0 < D) (hV : PiTwoBound (realAdjoint V) D) (hC : 0 < C)
    (hc : ∀ (m : ℕ) (x : Fin m → Dual ℝ Y),
      Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ C * gaussianMean x) (x : Fin d → Dual ℝ Y) :
    |∑ i, x i (V (unitVec ℝ i))| ≤ (2 * D * C) * gaussianMean x := by
  let e := (InnerProductSpace.toDual ℝ (Hilb ℝ d)).symm
  let Z := e.toContinuousLinearEquiv.toContinuousLinearMap.comp (realAdjoint V)
  have hZ : PiTwoBound Z D := by
    apply piTwoBound_comp_contraction _ _ hV
    exact e.toLinearIsometry.norm_toContinuousLinearMap_le
  obtain ⟨m, f, M, hMZ, hM, hf⟩ := exists_exact_finite_coefficients Z hD hZ
  let L := gaussianColumnMap x
  let y (j : Fin m) := L (M (unitVec ℝ j))
  have hcoord (i : Fin d) : Z (x i) i = x i (V (unitVec ℝ i)) := by
    have hh : ⟪Z (x i), unitVec ℝ i⟫_ℝ = x i (V (unitVec ℝ i)) :=
      InnerProductSpace.toDual_symm_apply
    simpa only [unitVec, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] using hh
  have hrow (i : Fin d) : Z (x i) = ∑ j, f j (x i) • M (unitVec ℝ j) := by
    rw [hMZ, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← euclidean_sum_unitVec (finiteRowsAnalysis f (x i))]
    simp only [map_sum, map_smul, finiteRowsAnalysis_eval]
  have hfrow (j : Fin m) : f j (y j) = ∑ i, f j (x i) * (M (unitVec ℝ j)) i := by
    simp only [y, L, gaussianColumnMap_apply, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hsum : (∑ i, x i (V (unitVec ℝ i))) = ∑ j, f j (y j) := by
    have heval (i : Fin d) : x i (V (unitVec ℝ i)) = ∑ j, f j (x i) * (M (unitVec ℝ j)) i := by
      have hh := congrArg (EuclideanSpace.proj i : Hilb ℝ d →L[ℝ] ℝ) (hrow i)
      simp only [map_sum, map_smul, smul_eq_mul] at hh
      exact (hcoord i).symm.trans hh
    simp_rw [heval, hfrow]
    exact Finset.sum_comm
  have hgauss : gaussianMean y ≤ gaussianMean x := by
    unfold gaussianMean
    rw [gaussianColumnMap_comp x M]
    exact integral_norm_stdGaussian_comp_le M hM L
  have hs : Real.sqrt (∑ j, ‖f j‖ ^ 2) ≤ 2 * D := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, hf.trans_eq (by ring)⟩
  rw [hsum]
  calc
    _ ≤ ∑ j, ‖f j‖ * ‖y j‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_sum_le_of_le Finset.univ fun j _ => (f j).le_opNorm _
    _ ≤ Real.sqrt (∑ j, ‖f j‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ (2 * D) * (C * gaussianMean x) :=
      mul_le_mul hs ((hc m y).trans (mul_le_mul_of_nonneg_left hgauss hC.le))
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

end ScalarPlusNuclear.Proofs
