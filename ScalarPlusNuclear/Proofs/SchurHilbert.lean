import ScalarPlusNuclear.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem orthonormal_weakly_null {x : ℕ → H} (hx : Orthonormal ℝ x)
    (f : Dual ℝ H) : Tendsto (fun n => f (x n)) atTop (𝓝 0) := by
  let y := (InnerProductSpace.toDual ℝ H).symm f
  have hf : InnerProductSpace.toDual ℝ H y = f :=
    (InnerProductSpace.toDual ℝ H).apply_symm_apply _
  have h (n : ℕ) : ⟪x n, y⟫_ℝ = f (x n) := by
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, hf]
  have hs := (hx.inner_products_summable y).tendsto_atTop_zero
  have hs' := (Real.continuous_sqrt.tendsto 0).comp hs
  rw [Real.sqrt_zero] at hs'
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have heq : ((fun a : ℝ => Real.sqrt a) ∘ fun n => ‖⟪x n,y⟫_ℝ‖ ^ 2) =
      fun n => ‖f (x n)‖ := by
    funext n
    rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), h n]
  rwa [heq] at hs'

/-- If a Hilbert-space operator has Schur range, it is uniformly small on the
unit vectors orthogonal to some finite-dimensional subspace. -/
theorem schur_hilbert_exists_small_complement (hSchur : HasSchurProperty ℝ X)
    (V : H →L[ℝ] X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Submodule ℝ H) (_ : FiniteDimensional ℝ W),
      ∀ x ∈ Wᗮ, ‖x‖ = 1 → ‖V x‖ ≤ ε := by
  classical
  by_contra h
  have bad (W : Submodule ℝ H) (hW : FiniteDimensional ℝ W) :
      ∃ x ∈ Wᗮ, ‖x‖ = 1 ∧ ε < ‖V x‖ := by
    by_contra! hs
    exact h ⟨W,hW,hs⟩
  let W (l : List H) : Submodule ℝ H := Submodule.span ℝ (l.toFinset : Set H)
  have pick (l : List H) : ∃ x ∈ (W l)ᗮ, ‖x‖ = 1 ∧ ε < ‖V x‖ :=
    bad (W l) (FiniteDimensional.span_of_finite ℝ l.toFinset.finite_toSet)
  choose tail htail hunit hlarge using pick
  let acc : ℕ → List H := Nat.rec [] (fun _ l => tail l :: l)
  let x (n : ℕ) := tail (acc n)
  have hmem {m n : ℕ} (hmn : m < n) : x m ∈ acc n := by
    induction n with
    | zero => omega
    | succ n ih =>
      change x m ∈ x n :: acc n
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hmn) with hlt | rfl
      · exact List.mem_cons_of_mem _ (ih hlt)
      · exact List.mem_cons_self
  have horth {m n : ℕ} (hmn : m < n) : ⟪x m, x n⟫_ℝ = 0 := by
    exact (Submodule.mem_orthogonal _ _).mp (htail (acc n)) (x m)
      (Submodule.subset_span (List.mem_toFinset.mpr (hmem hmn)))
  have hx : Orthonormal ℝ x := by
    rw [orthonormal_iff_ite]
    intro m n
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · simp [hmn.ne, horth hmn]
    · simp [show ‖x m‖ = 1 from hunit (acc m)]
    · rw [real_inner_comm]; simp [hnm.ne', horth hnm]
  have hconv : Tendsto (fun n => V (x n)) atTop (𝓝 0) :=
    hSchur (fun n => V (x n)) 0 fun f => by
      rw [map_zero]
      exact orthonormal_weakly_null hx (f.comp V)
  have hb := ge_of_tendsto hconv.norm (Eventually.of_forall fun n => (hlarge (acc n)).le)
  simp only [norm_zero] at hb
  exact (not_le_of_gt hε) hb

omit [CompleteSpace H] in
private theorem projection_error_le (V : H →L[ℝ] X) {ε : ℝ} (hε : 0 < ε)
    (W : Submodule ℝ H) [FiniteDimensional ℝ W]
    (hsmall : ∀ x ∈ Wᗮ, ‖x‖ = 1 → ‖V x‖ ≤ ε) :
    ‖V - V.comp W.starProjection‖ ≤ ε := by
  refine (V - V.comp W.starProjection).opNorm_le_bound hε.le fun x => ?_
  let z := x - W.starProjection x
  have hz : z ∈ Wᗮ := W.sub_starProjection_mem_orthogonal _
  have hzsmall : ‖V z‖ ≤ ε * ‖z‖ := by
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have he : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
      have h := hsmall _ (Wᗮ.smul_mem _ hz) he
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul] at h
      exact (div_le_iff₀ hr).mp h
  change ‖V x - V (W.starProjection x)‖ ≤ _
  rw [← map_sub]
  exact hzsmall.trans (mul_le_mul_of_nonneg_left (by
    change ‖x - W.starProjection x‖ ≤ _
    rw [← W.starProjection_orthogonal_val]
    exact (Wᗮ : Submodule ℝ H).norm_starProjection_apply_le _) hε.le)

/-- Finite-dimensional orthogonal compressions approximate any Hilbert-space
operator with Schur range in operator norm. -/
theorem schur_hilbert_finite_projection (hSchur : HasSchurProperty ℝ X)
    (V : H →L[ℝ] X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Submodule ℝ H) (hW : FiniteDimensional ℝ W),
      letI := hW
      ‖V - V.comp W.starProjection‖ ≤ ε := by
  obtain ⟨W,hW,hsmall⟩ := schur_hilbert_exists_small_complement hSchur V hε
  exact ⟨W,hW,projection_error_le V hε W hsmall⟩

end ScalarPlusNuclear.Proofs