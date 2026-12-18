import ScalarPlusNuclear.Consequences
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Topology.Sequences

noncomputable section

open Filter Topology
open Module.End

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem compact_shift_pow {T : Operators 𝕜 X} (hT : IsCompactOperator T) (a : 𝕜) (n : ℕ) :
    IsCompactOperator ⇑((T + a • (1 : Operators 𝕜 X)) ^ n - a ^ n • (1 : Operators 𝕜 X)) := by
  let D := T + a • (1 : Operators 𝕜 X)
  change IsCompactOperator ⇑(D ^ n - a ^ n • (1 : Operators 𝕜 X))
  induction n with
  | zero => simpa using (isCompactOperator_zero : IsCompactOperator (fun _ : X => (0 : X)))
  | succ n ih =>
    have heq : D ^ (n + 1) - a ^ (n + 1) • (1 : Operators 𝕜 X) =
        D * (D ^ n - a ^ n • 1) + a ^ n • T := by
      rw [pow_succ' D, pow_succ' a, mul_sub, mul_smul_comm, mul_one, show D = T + a • 1 from rfl,
        smul_add, smul_smul, mul_comm (a ^ n) a]
      abel
    rw [heq]
    exact (ih.clm_comp D).add (hT.smul _)

private theorem finiteDimensional_ker_shift_pow {T : Operators 𝕜 X} (hT : IsCompactOperator T)
    {z : 𝕜} (hz : z ≠ 0) (n : ℕ) :
    FiniteDimensional 𝕜 (((T - z • 1) ^ n : Operators 𝕜 X).ker) := by
  let D := T - z • (1 : Operators 𝕜 X)
  let K := (D ^ n).ker
  let c := -(-z) ^ n
  let A := D ^ n - (-z) ^ n • (1 : Operators 𝕜 X)
  have hA : IsCompactOperator A := by
    simpa only [D, A, sub_eq_add_neg, neg_smul] using compact_shift_pow hT (-z) n
  have hc : c ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr hz))
  have hAx (x : K) : A (x : X) = c • (x : X) := by
    have hx : (D ^ n) (x : X) = 0 := x.property
    simp [A, hx, c]
  have hAK (x : K) : A (x : X) ∈ K := by rw [hAx]; exact K.smul_mem _ x.property
  have hrest := (hA.comp_clm K.subtypeL).codRestrict hAK (D ^ n).isClosed_ker
  let M : K →L[𝕜] K := (A.comp K.subtypeL).codRestrict K hAK
  have hM : IsCompactOperator M := hrest
  have hMeq : M = c • (1 : Operators 𝕜 K) := by
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (hAx x)
  have hId : IsCompactOperator ⇑(c⁻¹ • M) := hM.smul c⁻¹
  rw [hMeq, smul_smul, inv_mul_cancel₀ hc, one_smul] at hId
  exact (isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜)).1 hId

/-- Every nonzero eigenvalue of a compact operator has finite algebraic multiplicity. -/
theorem finiteDimensional_maxGenEigenspace_of_compact {T : Operators 𝕜 X} (hT : IsCompactOperator T)
    {z : 𝕜} (hz : z ≠ 0) : FiniteDimensional 𝕜 (maxGenEigenspace T.toLinearMap z) := by
  let D := T - z • (1 : Operators 𝕜 X)
  let K (n : ℕ) := (D ^ n).ker
  have hclose (n : ℕ) : IsClosed (K n : Set X) := (D ^ n).isClosed_ker
  have hlin : D.toLinearMap = T.toLinearMap - z • (1 : Module.End 𝕜 X) := rfl
  have hK (n : ℕ) : K n = D.toLinearMap.iterateKer n := by
    change (LinearMap.ker (D ^ n).toLinearMap) = _
    rw [ContinuousLinearMap.toLinearMap_pow]
    rfl
  have hmono : Monotone K := by
    intro n m h
    rw [hK, hK]
    exact D.toLinearMap.iterateKer.monotone h
  have hstep (n : ℕ) (x : X) : x ∈ K (n + 1) ↔ D x ∈ K n := by
    change (D ^ (n + 1)) x = 0 ↔ (D ^ n) (D x) = 0
    rw [pow_succ D]
    rfl
  have hstay (n : ℕ) (hEq : K n = K (n + 1)) : ∀ m, K (n + m) = K n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      apply SetLike.ext
      intro x
      change x ∈ K (n + m + 1) ↔ x ∈ K n
      rw [hstep, ih, ← hstep, ← hEq]
  have hstable : ∃ n, K n = K (n + 1) := by
    by_contra! hne
    have hProper (n : ℕ) : ∃ x : K (n + 1), x ∉ (K n).comap (K (n + 1)).subtype := by
      by_contra! h
      apply hne n
      exact le_antisymm (hmono (Nat.le_succ _)) (fun x hx => h ⟨x, hx⟩)
    have hdist (n : ℕ) : ∃ x : X, x ∈ K (n + 1) ∧ ‖x‖ = 1 ∧
        ∀ y ∈ K n, 1 / 2 ≤ ‖x - y‖ := by
      obtain ⟨x, -, hnorm, hfar⟩ := riesz_lemma_of_lt_one
        (show IsClosed (((K n).comap (K (n + 1)).subtype : Submodule 𝕜 (K (n + 1))) : Set (K (n + 1))) from
          (hclose n).preimage continuous_subtype_val) (hProper n)
        (r := 1 / 2) (by norm_num)
      exact ⟨x, x.property, hnorm, fun y hy => hfar ⟨y, hmono (Nat.le_succ _) hy⟩ hy⟩
    choose x hmem hnorm hfar using hdist
    have hsep {m n : ℕ} (hmn : m < n) : ‖z‖ / 2 ≤ ‖T (x n) - T (x m)‖ := by
      have hDm : D (x m) ∈ K m := (hstep _ _).1 (hmem m)
      have hDn : D (x n) ∈ K n := (hstep _ _).1 (hmem n)
      let y := x m + z⁻¹ • (D (x m) - D (x n))
      have hy : y ∈ K n := (K n).add_mem (hmono hmn (hmem m))
        ((K n).smul_mem _ ((K n).sub_mem (hmono hmn.le hDm) hDn))
      have heq : T (x n) - T (x m) = z • (x n - y) := by
        dsimp only [y]
        rw [smul_sub, smul_add, smul_inv_smul₀ hz]
        simp only [D, sub_apply, smul_apply, one_apply_eq_self]
        abel
      rw [heq, norm_smul, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (hfar n y hy) (norm_nonneg _)
    obtain ⟨C, hc, hTC⟩ := hT.image_closedBall_subset_compact 1
    obtain ⟨y, -, σ, hσ, hy⟩ := hc.tendsto_subseq (x := fun n => T (x n))
      (fun n => hTC ⟨x n, by simp [Metric.mem_closedBall, dist_zero_right, hnorm n], rfl⟩)
    have hC := hy.cauchySeq
    rw [Metric.cauchySeq_iff'] at hC
    obtain ⟨N, hN⟩ := hC (‖z‖ / 2) (by positivity)
    exact (by
      simpa [dist_eq_norm_sub] using hN (N + 1) (Nat.le_succ N) :
        ‖T (x (σ (N + 1))) - T (x (σ N))‖ < ‖z‖ / 2).not_ge
      (hsep (hσ (Nat.lt_succ_self N)))
  obtain ⟨n, hn⟩ := hstable
  have heq : maxGenEigenspace T.toLinearMap z = K n := by
    apply SetLike.ext
    intro x
    rw [mem_maxGenEigenspace, ← hlin]
    constructor
    · rintro ⟨k, hk⟩
      have hm : x ∈ K k := by
        rw [hK]
        exact hk
      by_cases hkn : k ≤ n
      · exact hmono hkn hm
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hkn)
        rwa [hstay n hn m] at hm
    · intro hx
      refine ⟨n, ?_⟩
      rwa [hK] at hx
  rw [heq]
  exact finiteDimensional_ker_shift_pow hT hz n

end ScalarPlusNuclear.Proofs
