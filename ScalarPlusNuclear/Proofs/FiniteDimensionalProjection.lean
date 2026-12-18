import ScalarPlusNuclear.Proofs.SummingIdentity
import ScalarPlusNuclear.Consequences
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem piTwoBound_identity_of_finiteDimensional [FiniteDimensional 𝕜 X] :
    PiTwoBound (ContinuousLinearMap.id 𝕜 X) (Real.sqrt (Module.finrank 𝕜 X)) := by
  classical
  refine ⟨Real.sqrt_nonneg _, fun d L hL => ?_⟩
  let K := L.ker
  let M := Kᗮ
  let b := stdOrthonormalBasis 𝕜 M
  let c := EuclideanSpace.basisFun (Fin d) 𝕜
  have hdim : Module.finrank 𝕜 M ≤ Module.finrank 𝕜 X := by
    have h1 := K.finrank_add_finrank_orthogonal
    have h2 := L.toLinearMap.finrank_range_add_finrank_ker
    have h3 := Submodule.finrank_le (LinearMap.range L.toLinearMap)
    change Module.finrank 𝕜 K + Module.finrank 𝕜 M = Module.finrank 𝕜 (Hilb 𝕜 d) at h1
    change Module.finrank 𝕜 (LinearMap.range L.toLinearMap) + Module.finrank 𝕜 K =
      Module.finrank 𝕜 (Hilb 𝕜 d) at h2
    omega
  have hLproj (y : Hilb 𝕜 d) : L (M.starProjection y) = L y := by
    have hdiff := M.sub_starProjection_mem_orthogonal y
    change y - M.starProjection y ∈ (Kᗮ)ᗮ at hdiff
    rw [Submodule.orthogonal_orthogonal] at hdiff
    change L (y - M.starProjection y) = 0 at hdiff
    rw [map_sub, sub_eq_zero] at hdiff
    exact hdiff.symm
  have hnorm (i : Fin d) : ‖L (unitVec 𝕜 i)‖ ≤ ‖M.starProjection (unitVec 𝕜 i)‖ := by
    rw [← hLproj]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have hParseval (z : Hilb 𝕜 d) : ‖M.starProjection z‖ ^ 2 =
      ∑ j, ‖⟪(b j : Hilb 𝕜 d), z⟫_𝕜‖ ^ 2 := by
    change ‖M.orthogonalProjectionOnto z‖ ^ 2 = _
    rw [← b.sum_sq_norm_inner_right]
    apply Finset.sum_congr rfl
    intro j _
    change ‖⟪(b j : Hilb 𝕜 d), M.starProjection z⟫_𝕜‖ ^ 2 = _
    rw [← M.inner_starProjection_left_eq_right, M.starProjection_eq_self_iff.mpr (b j).property]
  have hsq : (∑ i, ‖M.starProjection (unitVec 𝕜 i)‖ ^ 2) = Module.finrank 𝕜 M := by
    simp only [hParseval]
    rw [Finset.sum_comm]
    have hrow (j : Fin (Module.finrank 𝕜 M)) :
        (∑ i, ‖⟪(b j : Hilb 𝕜 d), unitVec 𝕜 i⟫_𝕜‖ ^ 2) = 1 := by
      have h := c.sum_sq_norm_inner_left (b j : Hilb 𝕜 d)
      have hj : ‖(b j : Hilb 𝕜 d)‖ = 1 := b.norm_eq_one j
      simpa [c, unitVec, hj] using h
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  change Real.sqrt (∑ i, ‖L (unitVec 𝕜 i)‖ ^ 2) ≤ _
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ (∑ i, ‖M.starProjection (unitVec 𝕜 i)‖ ^ 2) := Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hnorm i)
    _ = _ := hsq
    _ ≤ _ := by exact_mod_cast hdim

/-- Finite subspaces admit projections with a norm bound proportional to the square root
of their dimension. The proof uses finite Pietsch domination and Hahn–Banach. -/
theorem exists_projection_norm_le_four_sqrt (U : Submodule 𝕜 X) [FiniteDimensional 𝕜 U]
    (hU : 0 < Module.finrank 𝕜 U) : ∃ P : Operators 𝕜 X, P * P = P ∧
      LinearMap.range P.toLinearMap = U ∧ ‖P‖ ≤ 4 * Real.sqrt (Module.finrank 𝕜 U) := by
  let C := Real.sqrt (Module.finrank 𝕜 U)
  have hC : 0 < C := Real.sqrt_pos.2 (by exact_mod_cast hU)
  have hExt (f : Dual 𝕜 U) : ∃ g : Dual 𝕜 X, ‖g‖ ≤ ‖f‖ ∧ ∀ x : U, g x = f x := by
    obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq U f
    exact ⟨g, hn.le, hg⟩
  obtain ⟨m, J, hJ, hJlower⟩ := finite_dimensional_compressionAlong U.subtypeₗᵢ hExt hC
    piTwoBound_identity_of_finiteDimensional
  let j := J.comp U.subtypeL
  have hJinj : Function.Injective j := by
    intro a b hab
    have hz : ‖j (a - b)‖ = 0 := by simp [map_sub, hab]
    have h := hJlower (a - b)
    change (4 * C)⁻¹ * ‖a - b‖ ≤ ‖j (a - b)‖ at h
    rw [hz] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right h (by positivity)) (norm_nonneg _)))
  let R := j.range
  let E := LinearEquiv.ofInjective j.toLinearMap hJinj
  let inv : R →L[𝕜] U := LinearMap.toContinuousLinearMap E.symm.toLinearMap
  let P := U.subtypeL.comp (inv.comp (R.orthogonalProjectionOnto.comp J))
  have hPfix (x : U) : P x = (x : X) := by
    have hx : J x ∈ R := ⟨x, rfl⟩
    have horth : R.orthogonalProjectionOnto (J x) = E x := by
      apply Subtype.ext
      exact R.starProjection_eq_self_iff.mpr hx
    change (E.symm (R.orthogonalProjectionOnto (J x)) : X) = x
    rw [horth, E.symm_apply_apply]
  have hRange : LinearMap.range P.toLinearMap = U := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact (inv (R.orthogonalProjectionOnto (J x))).property
    · intro x hx
      exact ⟨x, hPfix ⟨x, hx⟩⟩
  have hPidem : P * P = P := by
    ext x
    change P (P x) = P x
    exact hPfix ⟨P x, hRange ▸ LinearMap.mem_range_self P.toLinearMap x⟩
  have hInv (z : R) : ‖inv z‖ ≤ (4 * C) * ‖z‖ := by
    have h := hJlower (E.symm z)
    change (4 * C)⁻¹ * ‖inv z‖ ≤ ‖((E (E.symm z)) : Hilb 𝕜 m)‖ at h
    rw [E.apply_symm_apply] at h
    exact (inv_mul_le_iff₀ (show 0 < 4 * C by positivity)).1 h
  refine ⟨P, hPidem, hRange, ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  intro x
  change ‖inv (R.orthogonalProjectionOnto (J x))‖ ≤ (4 * C) * ‖x‖
  exact (hInv _).trans (mul_le_mul_of_nonneg_left
    ((R.norm_orthogonalProjectionOnto_apply_le _).trans ((J.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hJ))) (by positivity))

end ScalarPlusNuclear.Proofs
