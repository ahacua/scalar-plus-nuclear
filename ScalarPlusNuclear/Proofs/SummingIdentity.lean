import ScalarPlusNuclear.Proofs.FinitePietsch

noncomputable section

open Set Function Topology

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem exists_finite_norm_net [FiniteDimensional 𝕜 X] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (x : Fin n → X), (∀ i, ‖x i‖ = 1) ∧
      ∀ y : X, ‖y‖ = 1 → ∃ i, ‖y - x i‖ < δ := by
  classical
  have : ProperSpace X := FiniteDimensional.proper_rclike 𝕜 X
  let A := Metric.sphere (0 : X) 1
  have hA : IsCompact A := isCompact_sphere _ _
  have hs : A ⊆ ⋃ z : A, Metric.ball (z : X) δ := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self hδ⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover (fun z : A => Metric.ball (z : X) δ)
    (fun _ => Metric.isOpen_ball) hs
  let e : Fin (Fintype.card ↥s) ≃ ↥s := (Fintype.equivFin ↥s).symm
  let x (i : Fin (Fintype.card ↥s)) := (((e i).val : A) : X)
  refine ⟨_, x, fun i => mem_sphere_zero_iff_norm.mp (e i).val.property, ?_⟩
  intro y hy
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hs (mem_sphere_zero_iff_norm.mpr hy))
  refine ⟨e.symm ⟨z, hz⟩, ?_⟩
  simpa [x, dist_eq_norm] using hyz

theorem finite_dimensional_compressionAlong {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [FiniteDimensional 𝕜 X] (e₀ : X →ₗᵢ[𝕜] Y)
    (hext : ∀ f : Dual 𝕜 X, ∃ g : Dual 𝕜 Y, ‖g‖ ≤ ‖f‖ ∧ ∀ x, g (e₀ x) = f x)
    {C : ℝ} (hpos : 0 < C)
    (hC : PiTwoBound (ContinuousLinearMap.id 𝕜 X) C) :
    ∃ (m : ℕ) (J : Y →L[𝕜] Hilb 𝕜 m), ‖J‖ ≤ 1 ∧
      ∀ y, (4 * C)⁻¹ * ‖y‖ ≤ ‖J (e₀ y)‖ := by
  let δ := (4 * C)⁻¹
  have hδ : 0 < δ := by positivity
  obtain ⟨n, x, hx, hnet⟩ := exists_finite_norm_net (𝕜 := 𝕜) (X := X) hδ
  obtain ⟨m, J', hJ', hxJ'⟩ := finitePietschAlong e₀ hext hpos hC x
    (ε := ((2 * C)⁻¹) ^ 2) (by positivity)
  let J := J'.comp e₀.toContinuousLinearMap
  have hJ : ‖J‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa only [one_mul] using mul_le_mul hJ' e₀.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one)
  have hxJ (i : Fin n) : ‖x i‖ ^ 2 / C ^ 2 - ((2 * C)⁻¹) ^ 2 ≤ ‖J (x i)‖ ^ 2 := hxJ' i
  have hroot (i : Fin n) : (2 * C)⁻¹ ≤ ‖J (x i)‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
    specialize hxJ i
    rw [hx i] at hxJ
    refine le_trans ?_ hxJ
    have hC0 := hpos.ne'
    field_simp
    norm_num
  have hSphere (y : X) (hy : ‖y‖ = 1) : δ ≤ ‖J y‖ := by
    obtain ⟨i, hi⟩ := hnet y hy
    have hd : ‖J (x i - y)‖ ≤ δ := by
      apply (J.le_opNorm _).trans
      rw [norm_sub_rev]
      simpa only [one_mul] using mul_le_mul hJ hi.le (norm_nonneg _) zero_le_one
    have hadd : ‖J (x i)‖ ≤ ‖J y‖ + δ := by
      have hEq : J (x i) = J y + J (x i - y) := by rw [← map_add]; congr 1; abel
      rw [hEq]
      exact (norm_add_le _ _).trans (add_le_add le_rfl hd)
    have ht : (2 * C)⁻¹ = 2 * δ := by dsimp [δ]; field_simp; norm_num
    linarith [hroot i, hadd]
  refine ⟨m, J', hJ', fun y => ?_⟩
  change δ * ‖y‖ ≤ ‖J y‖
  by_cases hy : y = 0
  · simp [hy]
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let y' := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
  have hy' : ‖y'‖ = 1 := by
    change ‖((‖y‖⁻¹ : ℝ) : 𝕜) • y‖ = 1
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  have h := hSphere y' hy'
  change δ ≤ ‖J (((‖y‖⁻¹ : ℝ) : 𝕜) • y)‖ at h
  rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hnorm.le)] at h
  simpa only [mul_comm ‖y‖ δ] using (le_inv_mul_iff₀ hnorm).1 h

private theorem finite_dimensional_compression [FiniteDimensional 𝕜 X] {C : ℝ} (hpos : 0 < C)
    (hC : PiTwoBound (ContinuousLinearMap.id 𝕜 X) C) :
    ∃ (m : ℕ) (J : X →L[𝕜] Hilb 𝕜 m), ‖J‖ ≤ 1 ∧
      ∀ y, (4 * C)⁻¹ * ‖y‖ ≤ ‖J y‖ :=
  finite_dimensional_compressionAlong (LinearIsometry.id : X →ₗᵢ[𝕜] X)
    (fun f => ⟨f, le_rfl, fun _ => rfl⟩) hpos hC

private theorem finrank_le_of_summingIdentity [FiniteDimensional 𝕜 X] {C : ℝ} (hpos : 0 < C)
    (hC : PiTwoBound (ContinuousLinearMap.id 𝕜 X) C) :
    (Module.finrank 𝕜 X : ℝ) ≤ C ^ 2 / ((4 * C)⁻¹) ^ 2 := by
  let δ := (4 * C)⁻¹
  have hδ : 0 < δ := by positivity
  obtain ⟨m, J, hJ, hJlower⟩ := finite_dimensional_compression hpos hC
  have hJinj : Injective J := by
    intro a b hab
    have hz : ‖J (a - b)‖ = 0 := by simp [map_sub, hab]
    have h := hJlower (a - b)
    rw [hz] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hδ) (norm_nonneg _)))
  let R := LinearMap.range J.toLinearMap
  let E := LinearEquiv.ofInjective J.toLinearMap hJinj
  let Q : R →L[𝕜] X := LinearMap.toContinuousLinearMap E.symm.toLinearMap
  let b := stdOrthonormalBasis 𝕜 R
  let W := b.repr.symm
  let d := Module.finrank 𝕜 R
  let L₀ : Hilb 𝕜 d →L[𝕜] X := Q.comp W.toContinuousLinearEquiv.toContinuousLinearMap
  let L : Hilb 𝕜 d →L[𝕜] X := (δ : 𝕜) • L₀
  have hJ₀ (z : Hilb 𝕜 d) : ‖J (L₀ z)‖ = ‖z‖ := by
    change ‖J (E.symm (W z))‖ = _
    change ‖((E (E.symm (W z))) : Hilb 𝕜 m)‖ = _
    rw [E.apply_symm_apply]
    exact W.norm_map z
  have hLn (z : Hilb 𝕜 d) : ‖L z‖ = δ * ‖L₀ z‖ := by
    change ‖(δ : 𝕜) • L₀ z‖ = _
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hδ.le]
  have hLNorm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [hLn, one_mul, ← hJ₀ z]
    exact hJlower _
  have hLCol (i : Fin d) : δ ≤ ‖L (unitVec 𝕜 i)‖ := by
    have hz : ‖unitVec 𝕜 i‖ = 1 := by simp [unitVec, EuclideanSpace.single]
    have h : 1 ≤ ‖L₀ (unitVec 𝕜 i)‖ := by
      rw [← hz, ← hJ₀]
      exact (J.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hJ)
    rw [hLn]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h hδ.le
  have hTest := (Real.sqrt_le_iff.mp (hC.2 d L hLNorm)).2
  change (∑ i, ‖L (unitVec 𝕜 i)‖ ^ 2) ≤ C ^ 2 at hTest
  have hdim : (d : ℝ) * δ ^ 2 ≤ C ^ 2 := calc
    _ = ∑ _ : Fin d, δ ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ _ := (Finset.sum_le_sum fun i _ => (sq_le_sq₀ hδ.le (norm_nonneg _)).2 (hLCol i)).trans hTest
  have hdeq : d = Module.finrank 𝕜 X := E.finrank_eq.symm
  exact (le_div_iff₀ (sq_pos_of_pos hδ)).2 (by simpa only [hdeq] using hdim)

theorem finiteDimensional_of_piTwoBound_identity {C : ℝ} (hpos : 0 < C)
    (hC : PiTwoBound (ContinuousLinearMap.id 𝕜 X) C) : FiniteDimensional 𝕜 X := by
  by_contra hX
  let B := Module.Free.ChooseBasisIndex 𝕜 X
  let b := Module.Free.chooseBasis 𝕜 X
  have : Infinite B := by
    by_contra! h
    exact hX b.finiteDimensional_of_finite
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 / ((4 * C)⁻¹) ^ 2)
  let e : Fin n ↪ B := Fin.valEmbedding.trans (Infinite.natEmbedding B)
  let U := Submodule.span 𝕜 (range (b ∘ e : Fin n → X))
  have : FiniteDimensional 𝕜 U := FiniteDimensional.span_of_finite 𝕜 (finite_range _)
  have hU : (Module.finrank 𝕜 U : ℝ) = n := by
    unfold U
    rw [finrank_span_eq_card (b.linearIndependent.comp e e.injective), Fintype.card_fin]
  have hCU : PiTwoBound (ContinuousLinearMap.id 𝕜 U) C := by
    refine ⟨hC.1, fun d L hL => ?_⟩
    let L' := U.subtypeL.comp L
    have hL' : ‖L'‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa only [one_mul] using mul_le_mul U.norm_subtypeL_le hL (norm_nonneg _) zero_le_one)
    exact hC.2 d L' hL'
  exact (not_lt_of_ge (hU ▸ finrank_le_of_summingIdentity hpos hCU)) hn

end ScalarPlusNuclear.Proofs
