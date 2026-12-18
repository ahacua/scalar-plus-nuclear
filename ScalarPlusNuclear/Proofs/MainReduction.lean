import ScalarPlusNuclear.Proofs.Schedule
import ScalarPlusNuclear.Families

noncomputable section

open TopologicalSpace

namespace ScalarPlusNuclear.Proofs

theorem construction_infiniteDimensional {r : ACRun} {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (c : Construction r X) :
    ¬ FiniteDimensional ℝ X := by
  intro h
  let n := Module.finrank ℝ X + 1
  have hnorm (x : Hilb ℝ (2 * n)) : ‖c.J n x‖ = ‖x‖ := by
    simpa using c.hilbertSum n (Nat.succ_pos _) 0 (c.E n).zero_mem x
  let J : Hilb ℝ (2 * n) →ₗᵢ[ℝ] X :=
    { toLinearMap := (c.J n).toLinearMap
      norm_map' := hnorm }
  have hdim := LinearMap.finrank_le_finrank_of_injective J.injective
  rw [finrank_euclideanSpace_fin] at hdim
  dsimp [n] at hdim
  omega

theorem construction_separable {r : ACRun} {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (c : Construction r X) :
    SeparableSpace X := by
  let s : Set X := ⋃ n : ℕ, (c.E (n + 1) : Set X)
  have hsep : IsSeparable s := by
    apply IsSeparable.iUnion
    intro n
    let _ := c.finiteStage (n + 1) (Nat.succ_pos _)
    exact IsSeparable.of_subtype _
  have hdense : Dense s := by
    apply c.dense.mono
    rintro x ⟨n, hn, hx⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact Set.mem_iUnion.2 ⟨m, hx⟩
  have h : IsSeparable (Set.univ : Set X) := hdense.closure_eq ▸ hsep.closure
  exact isSeparable_univ_iff.mp h

theorem mainProperties_of_construction {r : ACRun} {X : Space ℝ}
    (c : Construction r X.carrier)
    (h31 : ScalarPlusNuclear.Lemma31) (h62 : ScalarPlusNuclear.Proposition62)
    (h71 : ScalarPlusNuclear.Lemma71) (h73 : ScalarPlusNuclear.Proposition73) :
    MainProperties X := by
  obtain ⟨hX, hXstar⟩ := h71 r X.carrier c
  refine ⟨construction_infiniteDimensional c, construction_separable c,
    h31 r X.carrier c, ?_, hX, hXstar⟩
  intro T
  obtain ⟨a, ha⟩ := h62 r X.carrier c T
  obtain ⟨_, _, h⟩ := h73 r X.carrier c X.carrier hX
  exact ⟨a, (h _ _ ha).1⟩

theorem theorem12Real_of_constructions
    (hbranch : ScalarPlusNuclear.BranchConstructions) (hbetween : ScalarPlusNuclear.BetweenBranches)
    (h31 : ScalarPlusNuclear.Lemma31) (h62 : ScalarPlusNuclear.Proposition62)
    (h71 : ScalarPlusNuclear.Lemma71) (h73 : ScalarPlusNuclear.Proposition73) :
    ScalarPlusNuclear.Theorem12 ℝ := by
  obtain ⟨r, X, c, hindices⟩ := hbranch
  exact ⟨X, fun α => mainProperties_of_construction (c α) h31 h62 h71 h73,
    fun α β hαβ T => (hbetween r X c hindices α β hαβ T).2⟩

theorem theorem11_of_theorem12 {𝕜 : Type} [RCLike 𝕜]
    (h : ScalarPlusNuclear.Theorem12 𝕜) : ScalarPlusNuclear.Theorem11 𝕜 := by
  obtain ⟨X, hX, _⟩ := h
  exact ⟨X (fun _ => false), hX (fun _ => false)⟩

end ScalarPlusNuclear.Proofs
