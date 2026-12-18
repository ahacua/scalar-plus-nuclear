import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section

open Set Topology

namespace ScalarPlusNuclear.Proofs

private theorem functional_sum_single {d : ℕ} (F : (Fin d → ℝ) →L[ℝ] ℝ) (x : Fin d → ℝ) :
    F x = ∑ i, F (Pi.single i 1) * x i := by
  have h : (∑ i, x i • Pi.single i (1 : ℝ)) = x := by
    ext j
    simp [Pi.single_apply, mul_ite]
  calc
    F x = F (∑ i, x i • Pi.single i (1 : ℝ)) := congrArg F h.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- The coordinatewise majorization criterion for the closed convex hull of a bounded set. -/
theorem exists_mem_closure_convexHull_ge {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : Bornology.IsBounded S) (a : Fin d → ℝ)
    (hweights : ∀ w : Fin d → ℝ, (∀ i, 0 ≤ w i) →
      ∃ x ∈ S, (∑ i, w i * a i) ≤ ∑ i, w i * x i) :
    ∃ x ∈ closure (convexHull ℝ S), a ≤ x := by
  let K := closure (convexHull ℝ S)
  have hKc : Convex ℝ K := (convex_convexHull ℝ S).closure
  have hK : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (isBounded_convexHull.mpr hS).closure
  by_contra! h
  have hdisj : Disjoint K (Ici a) := Set.disjoint_left.mpr fun x hx hx' => h x hx hx'
  obtain ⟨F, u, v, hu, huv, hv⟩ :=
    geometric_hahn_banach_compact_closed hKc hK (convex_Ici a) isClosed_Ici hdisj
  have hva : v < F a := hv a self_mem_Ici
  have hnonneg (i : Fin d) : 0 ≤ F (Pi.single i 1) := by
    by_contra! hn
    let c := F (Pi.single i 1)
    have hc : 0 < -c := by dsimp [c]; linarith
    let t := (F a - v) / (-c)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hva.le) hc.le
    have hm : a + t • Pi.single i (1 : ℝ) ∈ Ici a := by
      intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, le_add_iff_nonneg_right]
      exact mul_nonneg ht (by simp [Pi.single_apply]; split <;> norm_num)
    have h := hv _ hm
    rw [map_add, map_smul, smul_eq_mul] at h
    change v < F a + t * c at h
    have hcancel : t * (-c) = F a - v := div_mul_cancel₀ _ hc.ne'
    linarith [show t * (-c) = -(t * c) by ring]
  obtain ⟨x, hx, hxw⟩ := hweights (fun i => F (Pi.single i 1)) hnonneg
  have hfa : F a ≤ F x := by simpa only [functional_sum_single F a, functional_sum_single F x] using hxw
  have hxu := hu x (subset_closure (subset_convexHull ℝ S hx))
  linarith

end ScalarPlusNuclear.Proofs
