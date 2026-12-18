import ScalarPlusNuclear.Proofs.NuclearLimit
import ScalarPlusNuclear.Proofs.SchurHilbert

noncomputable section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {E H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem piTwoBound_postcompose_contraction {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {A : E →L[ℝ] H} {b : ℝ}
    (hA : PiTwoBound A b) (P : H →L[ℝ] W) (hP : ‖P‖ ≤ 1) :
    PiTwoBound (P.comp A) b := by
  refine ⟨hA.1, fun d L hL => ?_⟩
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)) (hA.2 d L hL)
  let x := A (L (unitVec ℝ i))
  change ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (P.le_opNorm x).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (norm_nonneg x))

private theorem norm_orthogonalProjectionOnto_le_one (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] : ‖W.orthogonalProjectionOnto‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [one_mul] using W.norm_orthogonalProjectionOnto_apply_le u

private theorem norm_projection_error_mono (V : H →L[ℝ] Y) {U W : Submodule ℝ H}
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] (h : U ≤ W) :
    ‖V - V.comp W.starProjection‖ ≤ ‖V - V.comp U.starProjection‖ := by
  have heq : V - V.comp W.starProjection =
      (V - V.comp U.starProjection).comp Wᗮ.starProjection := by
    rw [Submodule.starProjection_orthogonal]
    simp only [comp_sub, sub_comp, comp_id, comp_assoc, Submodule.starProjection_comp_starProjection_of_le h]
    abel
  have hP : ‖Wᗮ.starProjection‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by
      simpa only [one_mul] using (Wᗮ : Submodule ℝ H).norm_starProjection_apply_le u)
  rw [heq]
  exact (opNorm_comp_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hP)

/-- The finite-factor nuclear estimate passes to a factorization through an
arbitrary real Hilbert space when the range has the Schur property. -/
theorem nuclearBound_of_finite_hilbert_estimates [CompleteSpace H] [CompleteSpace Y]
    (hSchur : HasSchurProperty ℝ Y) (V : H →L[ℝ] Y) (A : E →L[ℝ] H)
    {C b : ℝ} (hC : 0 ≤ C) (hA : PiTwoBound A b)
    (hFin : ∀ (W : Submodule ℝ H) [FiniteDimensional ℝ W] (U : E →L[ℝ] W) (Z : W →L[ℝ] Y),
      PiTwoBound U b → NuclearBound (Z.comp U) (C * b * ‖Z‖)) :
    NuclearBound (V.comp A) (C * b * ‖V‖) := by
  let ε (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hε (n) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose W hW hErr using fun n => schur_hilbert_finite_projection hSchur V (hε n)
  let S (n : ℕ) : Submodule ℝ H := (Finset.range (n + 1)).sup W
  have hSmono : Monotone S := fun _ _ hmn => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hmn))
  have hWS (n : ℕ) : W n ≤ S n := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hS (n : ℕ) : (S n).FG := Submodule.fg_finset_sup _ W
    (fun i _ => (Submodule.fg_iff_finiteDimensional (W i)).2 (hW i))
  let instS (n : ℕ) := (Submodule.fg_iff_finiteDimensional (S n)).1 (hS n)
  let P (n : ℕ) := (S n).starProjection
  let U (n : ℕ) := (S n).orthogonalProjectionOnto.comp A
  let T (n : ℕ) := (V.comp (P n)).comp A
  have hPerr (n : ℕ) : ‖V - V.comp (P n)‖ ≤ ε n := by
    let _ := hW n
    exact (norm_projection_error_mono V (hWS n)).trans (hErr n)
  have hPU (n : ℕ) : PiTwoBound (U n) b :=
    piTwoBound_postcompose_contraction hA _ (norm_orthogonalProjectionOnto_le_one (S n))
  have hnormZ (n : ℕ) (Z : H →L[ℝ] Y) : ‖Z.comp (S n).subtypeL‖ ≤ ‖Z‖ :=
    (opNorm_comp_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (S n).norm_subtypeL_le)
  have hb : 0 ≤ b := hA.1
  have hbase (n : ℕ) : NuclearBound (T n) (C * b * ‖V‖) := by
    have hZ := hFin (S n) (U n) (V.comp (S n).subtypeL) (hPU n)
    have hfact : (V.comp (S n).subtypeL).comp (U n) = T n := rfl
    rw [hfact] at hZ
    exact nuclearBound_mono hZ (mul_le_mul_of_nonneg_left (hnormZ n V) (by positivity))
  have hnorm (n : ℕ) : ‖T n - V.comp A‖ ≤ ε n * ‖A‖ := by
    change ‖(V.comp (P n)).comp A - V.comp A‖ ≤ _
    rw [norm_sub_rev, ← sub_comp]
    exact (opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_right (hPerr n) (norm_nonneg _))
  have hlim : Tendsto T atTop (𝓝 (V.comp A)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hnorm
      (by simpa using hεlim.mul tendsto_const_nhds)
  refine nuclearBound_of_tendsto_of_ordered_cauchy hlim hbase fun δ hδ => ?_
  have htδ : Tendsto (fun m => (C * b) * ε m) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hεlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htδ).2 δ hδ)
  refine ⟨N, fun n m hm hmn => ?_⟩
  let Z := (V - V.comp (P m)).comp (S n).subtypeL
  have hfact : Z.comp (U n) = T n - T m := by
    have hPP : (P m).comp (P n) = P m :=
      Submodule.starProjection_comp_starProjection_of_le (hSmono hmn)
    ext x
    change V (P n (A x)) - V (P m (P n (A x))) = V (P n (A x)) - V (P m (A x))
    rw [show P m (P n (A x)) = P m (A x) from congrArg (fun F : H →L[ℝ] H => F (A x)) hPP]
  have hbZ := hFin (S n) (U n) Z (hPU n)
  rw [hfact] at hbZ
  exact nuclearBound_mono hbZ ((mul_le_mul_of_nonneg_left
    ((hnormZ n (V - V.comp (P m))).trans (hPerr m)) (by positivity)).trans (hN m hm).le)

end ScalarPlusNuclear.Proofs
