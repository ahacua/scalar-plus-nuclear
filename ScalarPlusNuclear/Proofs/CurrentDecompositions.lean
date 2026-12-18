import ScalarPlusNuclear.Current
import ScalarPlusNuclear.Proofs.FiniteDimensionalProjection
import ScalarPlusNuclear.Proofs.DisjointProjections
import ScalarPlusNuclear.Proofs.NuclearBound
import ScalarPlusNuclear.Proofs.SchauderBasis

noncomputable section

open Set

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Sharpen finite Pietsch compression by choosing the discretisation fine
enough to retain half of the lower bound on the entire unit sphere. -/
private theorem finite_dimensional_compression_half {Y : Type} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 X] (e : X →ₗᵢ[𝕜] Y)
    (hext : ∀ f : Dual 𝕜 X, ∃ g : Dual 𝕜 Y, ‖g‖ ≤ ‖f‖ ∧ ∀ x, g (e x) = f x)
    {C : ℝ} (hC : 0 < C) (hId : PiTwoBound (ContinuousLinearMap.id 𝕜 X) C) :
    ∃ (m : ℕ) (J : Y →L[𝕜] Hilb 𝕜 m), ‖J‖ ≤ 1 ∧
      ∀ x, (2 * C)⁻¹ * ‖x‖ ≤ ‖J (e x)‖ := by
  let δ := (4 * C)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨n, x, hx, hnet⟩ := exists_finite_norm_net (𝕜 := 𝕜) (X := X) hδ
  obtain ⟨m, J, hJ, hSample⟩ := finitePietschAlong e hext hC hId x
    (ε := δ ^ 2) (by positivity)
  let J₀ := J.comp e.toContinuousLinearMap
  have hJ₀ : ‖J₀‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa only [one_mul] using mul_le_mul hJ e.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one)
  have hC' : C ≠ 0 := hC.ne'
  have hroot (i : Fin n) : 3 * δ ≤ ‖J₀ (x i)‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
    have h := hSample i
    rw [hx i] at h
    refine le_trans ?_ h
    dsimp [δ]
    field_simp
    norm_num
  have hSphere (y : X) (hy : ‖y‖ = 1) : (2 * C)⁻¹ ≤ ‖J₀ y‖ := by
    obtain ⟨i, hi⟩ := hnet y hy
    have hd : ‖J₀ (x i - y)‖ ≤ δ := by
      refine ((J₀.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hJ₀)).trans ?_
      simpa only [norm_sub_rev] using hi.le
    have hsum : J₀ (x i) = J₀ y + J₀ (x i - y) := by simp [map_sub]
    have h := (hroot i).trans (hsum ▸ norm_add_le (J₀ y) (J₀ (x i - y)))
    have htwo : (2 * C)⁻¹ = 2 * δ := by dsimp [δ]; field_simp; norm_num
    linarith
  refine ⟨m, J, hJ, fun y => ?_⟩
  change (2 * C)⁻¹ * ‖y‖ ≤ ‖J₀ y‖
  by_cases hy : y = 0
  · simp [hy]
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let y' := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
  have hy' : ‖y'‖ = 1 := by
    dsimp only [y']
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hnorm.le),
      inv_mul_cancel₀ hnorm.ne']
  have h := hSphere y' hy'
  dsimp only [y'] at h
  rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hnorm.le)] at h
  simpa only [mul_comm ‖y‖] using (le_inv_mul_iff₀ hnorm).1 h

/-- A finite-dimensional subspace is the range of a projection of norm at most
twice the square root of its dimension. -/
theorem current_exists_projection_norm_le_two_sqrt (U : Submodule 𝕜 X)
    [FiniteDimensional 𝕜 U] (hU : 0 < Module.finrank 𝕜 U) :
    ∃ P : Operators 𝕜 X, P * P = P ∧ LinearMap.range P.toLinearMap = U ∧
      ‖P‖ ≤ 2 * Real.sqrt (Module.finrank 𝕜 U) := by
  let C := Real.sqrt (Module.finrank 𝕜 U)
  have hC : 0 < C := Real.sqrt_pos.2 (by exact_mod_cast hU)
  have hExt (f : Dual 𝕜 U) : ∃ g : Dual 𝕜 X, ‖g‖ ≤ ‖f‖ ∧ ∀ x : U, g x = f x := by
    obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq U f
    exact ⟨g, hn.le, hg⟩
  obtain ⟨m, J, hJ, hLower⟩ := finite_dimensional_compression_half U.subtypeₗᵢ hExt hC
    piTwoBound_identity_of_finiteDimensional
  let j := J.comp U.subtypeL
  have hδ : 0 < (2 * C)⁻¹ := by positivity
  have hj : Function.Injective j := by
    intro a b hab
    have hz : ‖j (a - b)‖ = 0 := by simp [map_sub, hab]
    have h : (2 * C)⁻¹ * ‖a - b‖ ≤ ‖j (a - b)‖ := hLower (a - b)
    rw [hz] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right h hδ) (norm_nonneg _)))
  let R := j.range
  let E := LinearEquiv.ofInjective j.toLinearMap hj
  let inv : R →L[𝕜] U := LinearMap.toContinuousLinearMap E.symm.toLinearMap
  let P := U.subtypeL.comp (inv.comp (R.orthogonalProjectionOnto.comp J))
  have hFix (x : U) : P x = (x : X) := by
    have hOrth : R.orthogonalProjectionOnto (J x) = E x := by
      apply Subtype.ext
      exact R.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
    change (E.symm (R.orthogonalProjectionOnto (J x)) : X) = x
    rw [hOrth, E.symm_apply_apply]
  have hRange : LinearMap.range P.toLinearMap = U := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact (inv (R.orthogonalProjectionOnto (J x))).property
    · intro x hx
      exact ⟨x, hFix ⟨x, hx⟩⟩
  have hProj : P * P = P := by
    ext x
    change P (P x) = P x
    exact hFix ⟨P x, hRange ▸ LinearMap.mem_range_self P.toLinearMap x⟩
  have hInv (z : R) : ‖inv z‖ ≤ (2 * C) * ‖z‖ := by
    have h := hLower (E.symm z)
    change (2 * C)⁻¹ * ‖inv z‖ ≤ ‖((E (E.symm z)) : Hilb 𝕜 m)‖ at h
    rw [E.apply_symm_apply] at h
    exact (inv_mul_le_iff₀ (show 0 < 2 * C by positivity)).1 h
  refine ⟨P, hProj, hRange, ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  intro x
  change ‖inv (R.orthogonalProjectionOnto (J x))‖ ≤ (2 * C) * ‖x‖
  exact (hInv _).trans (mul_le_mul_of_nonneg_left
    ((R.norm_orthogonalProjectionOnto_apply_le _).trans ((J.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hJ))) (by positivity))

theorem current_projectionBounds {𝕜 : Type} [RCLike 𝕜] : Current.ProjectionBounds 𝕜 := by
  intro X _ _ _ hX
  constructor
  · intro d hd
    obtain ⟨Q, _, hQR, hdim, _, _⟩ :=
      exists_disjoint_projections hX.2.1 (fun _ => d) (fun _ => hd)
    let U := LinearMap.range (Q 0).toLinearMap
    have : FiniteDimensional 𝕜 U := hQR 0
    obtain ⟨P, hP, hRange, hNorm⟩ := current_exists_projection_norm_le_two_sqrt U
      (show 0 < Module.finrank 𝕜 U from (hdim 0).symm ▸ hd)
    refine ⟨P, hP, ?_, hRange ▸ hdim 0, ?_⟩
    · change FiniteDimensional 𝕜 (LinearMap.range P.toLinearMap)
      rw [hRange]
      infer_instance
    · rw [← hdim 0]
      exact hNorm
  · obtain ⟨a, ha, hProj⟩ := projectionEstimates X hX.2
    obtain ⟨b, hb, hCost⟩ := uniform_nuclearBound_of_compact hX.2
    refine ⟨max a b, ha.trans_le (le_max_left _ _), ?_, fun P hP => ⟨(hProj P hP).1, ?_⟩⟩
    · intro S hS
      obtain ⟨h₀, hR⟩ := hCost S (isNuclear_isCompactOperator hS)
      have hle := mul_le_mul_of_nonneg_right (le_max_right a b) (norm_nonneg S)
      refine ⟨h₀.trans hle, fun ε hε => ?_⟩
      obtain ⟨f, y, hRep, hF⟩ := hR ε hε
      exact ⟨f, y, hRep, hF.trans_le (add_le_add_left hle ε)⟩
    · intro hFin
      exact ((hProj P hP).2 hFin).trans (mul_le_mul_of_nonneg_right
        (le_max_left a b) (sq_nonneg _))

private theorem current_noFiniteDimensionalDecomposition [CompleteSpace X]
    (hX : SectionNineHypotheses 𝕜 X) : ¬ Current.HasFiniteDimensionalDecomposition 𝕜 X := by
  rintro ⟨P, -, hstep, hMul, hlim⟩
  obtain ⟨a, ha, hProj⟩ := projectionEstimates X hX
  obtain ⟨C, hC⟩ := banach_steinhaus (σ₁₂ := RingHom.id 𝕜) (g := P) (fun x => by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto (fun n => P n x) (hlim x))
    exact ⟨C, fun n => hC _ (mem_range_self n)⟩)
  let U (n : ℕ) := LinearMap.range (P n).toLinearMap
  have hIdem (n : ℕ) : P n * P n = P n := by simpa using hMul n n
  have hRank (n : ℕ) : Module.finrank 𝕜 (U n) < Module.finrank 𝕜 (U (n + 1)) := by
    have : FiniteDimensional 𝕜 (U (n + 1)) := (hstep (n + 1)).1
    apply Submodule.finrank_lt_finrank_of_lt
    apply lt_of_le_of_ne
    · rintro _ ⟨x, rfl⟩
      exact ⟨P n x, DFunLike.congr_fun (by simpa using hMul (n + 1) n : P (n + 1) * P n = P n) x⟩
    · intro hEq
      apply (hstep n).2
      ext x
      have hx : P (n + 1) x ∈ U n := hEq.symm ▸ LinearMap.mem_range_self (P (n + 1)).toLinearMap x
      obtain ⟨y, hy⟩ := hx
      have hFix : P n (P (n + 1) x) = P (n + 1) x := by
        rw [← hy]
        exact DFunLike.congr_fun (hIdem n) y
      have hComp := DFunLike.congr_fun (by simpa using hMul n (n + 1) : P n * P (n + 1) = P n) x
      exact hComp.symm.trans hFix
  have hGrow (n : ℕ) : n ≤ Module.finrank 𝕜 (U n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hRank n))
  obtain ⟨n, hn⟩ := exists_nat_gt (a * C ^ 2)
  have hUpper := (hProj (P n) (hIdem n)).2 (hstep n).1
  have hle : (n : ℝ) ≤ Module.finrank 𝕜 (U n) := by exact_mod_cast hGrow n
  exact (not_lt_of_ge (hle.trans (hUpper.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hC n) 2) ha.le)))) hn

theorem current_noDecompositions_of_noSchauderBasis (hB : ScalarPlusNuclear.NoSchauderBasis 𝕜) :
    Current.NoDecompositions 𝕜 := by
  intro X _ _ _ hX
  exact ⟨current_noFiniteDimensionalDecomposition hX.2, hB X hX.2⟩

end ScalarPlusNuclear.Proofs
