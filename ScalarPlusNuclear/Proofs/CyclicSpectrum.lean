import ScalarPlusNuclear.Consequences

noncomputable section

namespace ScalarPlusNuclear.Proofs

open Module.End

variable {𝕜 E F : Type} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

private theorem cyclic_mapsTo_maxGen (P : E →ₗ[𝕜] F) (Q : F →ₗ[𝕜] E) (z : 𝕜) :
    Set.MapsTo P (maxGenEigenspace (Q.comp P) z) (maxGenEigenspace (P.comp Q) z) :=
  mapsTo_genEigenspace_of_comp P (LinearMap.comp_assoc _ _ _) z ⊤

private theorem cyclic_injective_maxGen (P : E →ₗ[𝕜] F) (Q : F →ₗ[𝕜] E)
    {z : 𝕜} (hz : z ≠ 0) {x : E} (hx : x ∈ maxGenEigenspace (Q.comp P) z)
    (hPx : P x = 0) : x = 0 := by
  let D := Q.comp P - z • (1 : Module.End 𝕜 E)
  obtain ⟨n, hn⟩ := (mem_maxGenEigenspace _ _ _).1 hx
  change (D ^ n) x = 0 at hn
  induction n generalizing x with
  | zero => simpa using hn
  | succ n ih =>
    have hDx : D x = -(z • x) := by
      simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, hPx, map_zero,
        LinearMap.smul_apply, Module.End.one_apply, zero_sub]
    have hDP : P (D x) = 0 := by rw [hDx]; simp [hPx]
    have hDn : (D ^ n) (D x) = 0 := by simpa only [pow_succ, Module.End.mul_apply] using hn
    have hD0 : D x = 0 := ih
      ((mem_maxGenEigenspace _ _ _).2 ⟨n, hDn⟩) hDP hDn
    rw [hDx, neg_eq_zero] at hD0
    exact (smul_eq_zero.mp hD0).resolve_left hz

private theorem cyclic_surjective_maxGen (P : E →ₗ[𝕜] F) (Q : F →ₗ[𝕜] E)
    {z : 𝕜} (hz : z ≠ 0) (y : F) (hy : y ∈ maxGenEigenspace (P.comp Q) z) :
    ∃ x ∈ maxGenEigenspace (Q.comp P) z, P x = y := by
  let W := (maxGenEigenspace (Q.comp P) z).map P
  let D := P.comp Q - z • (1 : Module.End 𝕜 F)
  obtain ⟨n, hn⟩ := (mem_maxGenEigenspace _ _ _).1 hy
  change (D ^ n) y = 0 at hn
  suffices hw : y ∈ W by exact hw
  induction n generalizing y with
  | zero =>
    have hy0 : y = 0 := by simpa using hn
    rw [hy0]
    exact W.zero_mem
  | succ n ih =>
    have hDn : (D ^ n) (D y) = 0 := by simpa only [pow_succ, Module.End.mul_apply] using hn
    have hd : D y ∈ W := ih (D y) ((mem_maxGenEigenspace _ _ _).2 ⟨n, hDn⟩) hDn
    have hp : P (Q y) ∈ W := Submodule.mem_map_of_mem (cyclic_mapsTo_maxGen Q P z hy)
    have hs := W.sub_mem hp hd
    change P (Q y) - (P (Q y) - z • y) ∈ W at hs
    rw [sub_sub_cancel] at hs
    simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using W.smul_mem z⁻¹ hs

/-- A cyclic interchange preserves the maximal generalized eigenspaces at each nonzero scalar. -/
def cyclicMaxGenEigenspaceEquiv (P : E →ₗ[𝕜] F) (Q : F →ₗ[𝕜] E) {z : 𝕜} (hz : z ≠ 0) :
    maxGenEigenspace (Q.comp P) z ≃ₗ[𝕜] maxGenEigenspace (P.comp Q) z := by
  let U := maxGenEigenspace (Q.comp P) z
  let V := maxGenEigenspace (P.comp Q) z
  let L : U →ₗ[𝕜] V := (P.comp U.subtype).codRestrict V (fun x => cyclic_mapsTo_maxGen P Q z x.property)
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).2
    intro x hx
    apply Subtype.ext
    exact cyclic_injective_maxGen P Q hz x.property (congrArg Subtype.val hx)
  · intro y
    obtain ⟨x, hx, hxy⟩ := cyclic_surjective_maxGen P Q hz (y : F) y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

theorem eigenvaluesInLp_cyclic {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (P : U →ₗ[ℂ] V) (Q : V →ₗ[ℂ] U) (p : ℝ) :
    EigenvaluesInLp (Q.comp P) p ↔ EigenvaluesInLp (P.comp Q) p := by
  have hfin {z : ℂ} (hz : z ≠ 0) := (cyclicMaxGenEigenspaceEquiv P Q hz).finrank_eq
  have hfun : (fun z : {z : ℂ // z ≠ 0} =>
      (Module.finrank ℂ (maxGenEigenspace (Q.comp P) z.val) : ℝ) * ‖z.val‖ ^ p) =
      (fun z : {z : ℂ // z ≠ 0} =>
        (Module.finrank ℂ (maxGenEigenspace (P.comp Q) z.val) : ℝ) * ‖z.val‖ ^ p) := by
    funext z
    rw [hfin z.property]
  unfold EigenvaluesInLp
  rw [hfun]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · intro h z hz
    let := h z hz
    exact (cyclicMaxGenEigenspaceEquiv P Q hz).finiteDimensional
  · intro h z hz
    let := h z hz
    exact (cyclicMaxGenEigenspaceEquiv P Q hz).symm.finiteDimensional

end ScalarPlusNuclear.Proofs
