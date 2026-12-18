import ScalarPlusNuclear.Proofs.ExtendedGram
import Mathlib.Analysis.Normed.Lp.lpSpace

noncomputable section

open Set Topology
open scoped ENNReal

namespace ScalarPlusNuclear.Proofs

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev UnitDual (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Metric.closedBall (0 : Dual ℝ E) 1

abbrev DualBallTable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  lp (fun _ : UnitDual E => ℝ) ∞

def evaluationTable : E →L[ℝ] DualBallTable E :=
  let L : E →ₗ[ℝ] DualBallTable E :=
    { toFun := fun x => ⟨fun f => f.val x, memℓp_infty ⟨‖x‖, by
        rintro _ ⟨f, rfl⟩
        simpa only [one_mul] using f.val.le_of_opNorm_le (mem_closedBall_zero_iff.mp f.prop) x⟩⟩
      map_add' := by intro x y; ext f; exact map_add f.val x y
      map_smul' := by intro c x; ext f; exact map_smul f.val c x }
  L.mkContinuous 1 fun x => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg _) fun f => by
      change ‖f.val x‖ ≤ ‖x‖
      simpa only [one_mul] using f.val.le_of_opNorm_le (mem_closedBall_zero_iff.mp f.prop) x

def dualBallEval (f : UnitDual E) : Dual ℝ (DualBallTable E) :=
  lp.evalCLM ℝ (fun _ : UnitDual E => ℝ) ∞ f

theorem dualBallEval_norm (f : UnitDual E) : ‖dualBallEval f‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  change ‖z f‖ ≤ 1 * ‖z‖
  rw [one_mul]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero z f

def tableGrams (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (PietschPairing (DualBallTable E)) :=
  closure (convexHull ℝ (Set.range fun f : UnitDual E => dualGram (dualBallEval f)))

theorem tableGrams_subset : tableGrams E ⊆ pietschGramHull (DualBallTable E) := by
  refine closure_mono (convexHull_mono ?_)
  rintro _ ⟨f, rfl⟩
  exact ⟨dualBallEval f, mem_closedBall_zero_iff.mpr (dualBallEval_norm f), rfl⟩

theorem exists_dominating_tableGram {S : E →L[ℝ] F} {B : ℝ}
    (hB : 0 < B) (hS : PiTwoBound S B) :
    ∃ q ∈ tableGrams E, ∀ x, ‖S x‖ ^ 2 ≤ B ^ 2 * q (evaluationTable x, evaluationTable x) := by
  obtain ⟨q, hq, h⟩ := exists_dominating_gram_of_extensions hB hS evaluationTable
    (Set.range (dualBallEval (E := E))) (by rintro _ ⟨f, rfl⟩; exact dualBallEval_norm f)
    (fun f hf => ⟨dualBallEval ⟨f, mem_closedBall_zero_iff.mpr hf⟩, Set.mem_range_self _, rfl⟩)
  have hset : dualGram '' Set.range (dualBallEval (E := E)) =
      Set.range (fun f : UnitDual E => dualGram (dualBallEval f)) := by
    ext u
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      exact ⟨f, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨dualBallEval f, ⟨f, rfl⟩, rfl⟩
  refine ⟨q, ?_, h⟩
  unfold tableGrams
  rwa [← hset]

def tableIndicator (s : Set (UnitDual E)) : DualBallTable E :=
  ⟨s.indicator (fun _ => 1), memℓp_infty ⟨1, by
    rintro _ ⟨f, rfl⟩
    by_cases h : f ∈ s <;> simp [h]⟩⟩

private theorem tableGram_linear_bound
    (L : PietschPairing (DualBallTable E) →ₗ[ℝ] ℝ) (hL : Continuous L)
    {c : ℝ} (h : ∀ f : UnitDual E, L (dualGram (dualBallEval f)) ≤ c)
    {q : PietschPairing (DualBallTable E)} (hq : q ∈ tableGrams E) : L q ≤ c := by
  have hK : tableGrams E ⊆ L ⁻¹' Set.Iic c :=
    closure_minimal (convexHull_min (by rintro _ ⟨f, rfl⟩; exact h f)
      ((convex_Iic c).linear_preimage L)) (isClosed_Iic.preimage hL)
  exact hK hq

theorem tableGram_one {q : PietschPairing (DualBallTable E)} (hq : q ∈ tableGrams E) :
    q (1, 1) = 1 := by
  let L : PietschPairing (DualBallTable E) →ₗ[ℝ] ℝ := LinearMap.proj (1, 1)
  have hL : Continuous L := continuous_apply _
  have h (f : UnitDual E) : L (dualGram (dualBallEval f)) = 1 := by
    change (1 : DualBallTable E) f * (1 : DualBallTable E) f = 1
    simp [lp.infty_coeFn_one]
  apply le_antisymm (tableGram_linear_bound L hL (fun f => (h f).le) hq)
  have h' := tableGram_linear_bound (-L) hL.neg (c := -1) (fun f => by
    change -L (dualGram (dualBallEval f)) ≤ -1
    rw [h f]) hq
  exact neg_le_neg_iff.mp h'

theorem tableGram_indicators_disjoint {q : PietschPairing (DualBallTable E)}
    (hq : q ∈ tableGrams E) {s t : Set (UnitDual E)} (hst : Disjoint s t) :
    q (tableIndicator s, tableIndicator t) = 0 := by
  let L : PietschPairing (DualBallTable E) →ₗ[ℝ] ℝ :=
    LinearMap.proj (tableIndicator s, tableIndicator t)
  have hL : Continuous L := continuous_apply _
  have h (f : UnitDual E) : L (dualGram (dualBallEval f)) = 0 := by
    change s.indicator (fun _ => (1 : ℝ)) f * t.indicator (fun _ => (1 : ℝ)) f = 0
    by_cases hs : f ∈ s
    · have ht : f ∉ t := fun ht => Set.disjoint_left.mp hst hs ht
      simp [ht]
    · simp [hs]
  apply le_antisymm (tableGram_linear_bound L hL (fun f => (h f).le) hq)
  have h' := tableGram_linear_bound (-L) hL.neg (c := 0) (fun f => by
    change -L (dualGram (dualBallEval f)) ≤ 0
    rw [h f, neg_zero]) hq
  exact neg_nonpos.mp h'

theorem tableGram_indicator_bound {q : PietschPairing (DualBallTable E)}
    (hq : q ∈ tableGrams E) (u : DualBallTable E) (s : Set (UnitDual E)) :
    |q (u, tableIndicator s)| ≤ ‖u‖ * q (tableIndicator s, tableIndicator s) := by
  let L : PietschPairing (DualBallTable E) →ₗ[ℝ] ℝ := LinearMap.proj (u, tableIndicator s)
  let C : PietschPairing (DualBallTable E) →ₗ[ℝ] ℝ :=
    ‖u‖ • LinearMap.proj (tableIndicator s, tableIndicator s)
  have hL : Continuous L := continuous_apply _
  have hC : Continuous C := (continuous_apply _).const_mul _
  have h (f : UnitDual E) : |L (dualGram (dualBallEval f))| ≤ C (dualGram (dualBallEval f)) := by
    change |u f * s.indicator (fun _ => (1 : ℝ)) f| ≤
      ‖u‖ * (s.indicator (fun _ => (1 : ℝ)) f * s.indicator (fun _ => (1 : ℝ)) f)
    by_cases hf : f ∈ s
    · simpa only [indicator_of_mem hf, mul_one, ← Real.norm_eq_abs] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero u f
    · simp [hf]
  have upper : ∀ f : UnitDual E, (L - C) (dualGram (dualBallEval f)) ≤ 0 := fun f =>
    sub_nonpos.mpr ((le_abs_self _).trans (h f))
  have lower : ∀ f : UnitDual E, (-L - C) (dualGram (dualBallEval f)) ≤ 0 := fun f =>
    sub_nonpos.mpr ((neg_le_abs _).trans (h f))
  have hl : -L q ≤ C q :=
    sub_nonpos.mp (tableGram_linear_bound (-L - C) (hL.neg.sub hC) lower hq)
  have hu : L q ≤ C q :=
    sub_nonpos.mp (tableGram_linear_bound (L - C) (hL.sub hC) upper hq)
  change |L q| ≤ C q
  exact abs_le.mpr ⟨by linarith only [hl], hu⟩

end ScalarPlusNuclear.Proofs
