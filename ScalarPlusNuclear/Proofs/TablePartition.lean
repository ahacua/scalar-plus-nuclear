import ScalarPlusNuclear.Proofs.PietschTables
import Mathlib.Data.Int.Interval

noncomputable section

open scoped ENNReal

namespace ScalarPlusNuclear.Proofs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One finite partition approximates a finite family of bounded tables in the supremum norm. -/
theorem exists_tablePartition {m : ℕ} (a : Fin m → DualBallTable E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (cell : Fin k → Set (UnitDual E)) (c : Fin m → Fin k → ℝ),
      (∀ j, (cell j).Nonempty) ∧
      Pairwise (fun j l => Disjoint (cell j) (cell l)) ∧
      (⋃ j, cell j) = Set.univ ∧
      ∀ i, ‖a i - ∑ j, c i j • tableIndicator (cell j)‖ ≤ ε := by
  classical
  let Labels := (i : Fin m) → Set.Icc ⌊-‖a i‖ / ε⌋ ⌊‖a i‖ / ε⌋
  let label (f : UnitDual E) : Labels := fun i => by
    have hb : |a i f| ≤ ‖a i‖ := by
      simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (a i) f
    exact ⟨⌊a i f / ε⌋, Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hb).1 hε.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hb).2 hε.le)⟩
  let _ : Fintype Labels := inferInstanceAs (Fintype ((i : Fin m) → Set.Icc ⌊-‖a i‖ / ε⌋ ⌊‖a i‖ / ε⌋))
  let R := Set.range label
  let _ : Fintype R := Fintype.ofFinite R
  let k := Fintype.card R
  let e : R ≃ Fin k := Fintype.equivFin R
  let bucket (f : UnitDual E) : Fin k := e ⟨label f, Set.mem_range_self f⟩
  let cell (j : Fin k) : Set (UnitDual E) := {f | bucket f = j}
  let c (i : Fin m) (j : Fin k) : ℝ := (((e.symm j).val i).val : ℝ) * ε
  refine ⟨k, cell, c, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨f, hf⟩ := (e.symm j).prop
    have hrep : (⟨label f, Set.mem_range_self f⟩ : R) = e.symm j := Subtype.ext hf
    refine ⟨f, ?_⟩
    change e ⟨label f, Set.mem_range_self f⟩ = j
    rw [hrep, e.apply_symm_apply]
  · intro j l hjl
    refine Set.disjoint_left.mpr fun f hfj hfl => hjl ?_
    exact hfj.symm.trans hfl
  · ext f
    constructor
    · exact fun _ => Set.mem_univ f
    · intro _
      exact Set.mem_iUnion.mpr ⟨bucket f, rfl⟩
  · intro i
    refine lp.norm_le_of_forall_le hε.le fun f => ?_
    have hsum : (∑ j, c i j • tableIndicator (cell j)) f = c i (bucket f) := by
      rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single (bucket f)]
      · change c i (bucket f) * (cell (bucket f)).indicator (fun _ => 1) f = _
        simp [cell]
      · intro j _ hj
        change c i j * (cell j).indicator (fun _ => 1) f = 0
        simp [cell, hj.symm]
      · simp
    have hc : c i (bucket f) = (⌊a i f / ε⌋ : ℝ) * ε := by
      simp [c, bucket, label]
    have hlower := (le_div_iff₀ hε).mp (Int.floor_le (a i f / ε))
    have hupper := (div_lt_iff₀ hε).mp (Int.lt_floor_add_one (a i f / ε))
    rw [add_mul, one_mul] at hupper
    rw [lp.coeFn_sub, Pi.sub_apply, hsum, hc, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hlower)]
    linarith only [hupper]

end ScalarPlusNuclear.Proofs
