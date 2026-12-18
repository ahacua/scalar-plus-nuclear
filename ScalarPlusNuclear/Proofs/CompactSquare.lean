import ScalarPlusNuclear.Proofs.Commutators
import ScalarPlusNuclear.Proofs.PointDerivation
import ScalarPlusNuclear.Proofs.TraceBlockStep

noncomputable section

open Set Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private def traceStep (hX : ¬ FiniteDimensional 𝕜 X) (n : ℕ) (P : TraceProjection 𝕜 X) :
    TraceBlockStep P ((2 : ℝ)⁻¹ ^ n) :=
  Classical.choice (exists_traceBlockStep hX P (by positivity))

private def traceChain (hX : ¬ FiniteDimensional 𝕜 X) : ℕ → TraceProjection 𝕜 X
  | 0 => TraceProjection.zero
  | n + 1 => (traceStep hX n (traceChain hX n)).next

private def traceTerm (hX : ¬ FiniteDimensional 𝕜 X) (n : ℕ) : Operators 𝕜 X :=
  (traceStep hX n (traceChain hX n)).term

private theorem traceChain_right (hX : ¬ FiniteDimensional 𝕜 X) {i j : ℕ} (hij : i ≤ j) :
    (traceChain hX j).proj * (traceChain hX i).proj = (traceChain hX i).proj := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact (traceChain hX 0).idempotent
  | succ j ih =>
    by_cases hi : i = j + 1
    · rw [hi]
      exact (traceChain hX (j + 1)).idempotent
    have hb : i ≤ j := by omega
    have hs : (traceChain hX (j + 1)).proj * (traceChain hX j).proj = (traceChain hX j).proj :=
      (traceStep hX j (traceChain hX j)).right
    calc
      _ = (traceChain hX (j + 1)).proj * ((traceChain hX j).proj * (traceChain hX i).proj) := by
        rw [ih hb]
      _ = _ := by rw [← mul_assoc, hs, ih hb]

private theorem traceTerm_mul_prev (hX : ¬ FiniteDimensional 𝕜 X) {i j : ℕ} (hij : i ≤ j) :
    traceTerm hX j * (traceChain hX i).proj = 0 := by
  have hs : traceTerm hX j * (traceChain hX j).proj = 0 := (traceStep hX j (traceChain hX j)).term_prev
  calc
    _ = traceTerm hX j * ((traceChain hX j).proj * (traceChain hX i).proj) := by rw [traceChain_right hX hij]
    _ = _ := by rw [← mul_assoc, hs, zero_mul]

private theorem traceChain_mul_term (hX : ¬ FiniteDimensional 𝕜 X) {i j : ℕ} (hij : i < j) :
    (traceChain hX j).proj * traceTerm hX i = traceTerm hX i := by
  have hs : (traceChain hX (i + 1)).proj * traceTerm hX i = traceTerm hX i :=
    (traceStep hX i (traceChain hX i)).next_term
  calc
    _ = (traceChain hX j).proj * ((traceChain hX (i + 1)).proj * traceTerm hX i) := by rw [hs]
    _ = _ := by rw [← mul_assoc, traceChain_right hX hij, hs]

variable [CompleteSpace X]

theorem exists_compact_invariantTraces_unbounded (hX : ¬ FiniteDimensional 𝕜 X) :
    ∃ T : Operators 𝕜 X, IsCompactOperator T ∧ ¬ InvariantTraceBounded T := by
  classical
  let S := traceTerm hX
  let T := ∑' n, S n
  have hsum : Summable S := Summable.of_norm_bounded
    (summable_geometric_of_norm_lt_one (show ‖(2 : ℝ)⁻¹‖ < 1 by norm_num))
    fun n => (traceStep hX n (traceChain hX n)).norm_le
  have hCompact : IsCompactOperator T := by
    apply isCompactOperator_of_tendsto hsum.hasSum
    exact Eventually.of_forall fun s => (compactEndomorphisms 𝕜 X).sum_mem fun n _ =>
      isFiniteRank_isCompactOperator (traceStep hX n (traceChain hX n)).term_finiteRank
  refine ⟨T, hCompact, ?_⟩
  rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ := exists_nat_gt B
  let R := (traceChain hX N).proj
  let W := R.range
  have : FiniteDimensional 𝕜 W := (traceChain hX N).finiteRank
  have hRange (i : Fin N) : LinearMap.range (S i).toLinearMap ≤ W := by
    rintro x ⟨y, rfl⟩
    exact ⟨S i y, DFunLike.congr_fun (traceChain_mul_term hX i.isLt) y⟩
  have htail (i : ℕ) (hi : N ≤ i) (x : W) : S i (x : X) = 0 := by
    obtain ⟨y, hy⟩ := x.property
    change R y = (x : X) at hy
    rw [← hy]
    exact DFunLike.congr_fun (traceTerm_mul_prev hX hi) y
  have hsumW (x : W) : T (x : X) = ∑ i : Fin N, S i x := by
    have hs := (ContinuousLinearMap.apply 𝕜 X (x : X)).hasSum hsum.hasSum
    change HasSum (fun i => S i (x : X)) (T x) at hs
    rw [← hs.tsum_eq, Fin.sum_univ_eq_sum_range (fun i => S i (x : X)) N]
    exact tsum_eq_sum fun i hi => htail i (by simpa only [Finset.mem_range, not_lt] using hi) x
  have hW (x : X) (hx : x ∈ W) : T x ∈ W := by
    rw [hsumW ⟨x, hx⟩]
    exact W.sum_mem fun i _ => hRange i ⟨x, rfl⟩
  let L (i : Fin N) : W →ₗ[𝕜] W := (S i).toLinearMap.restrict (fun x _ => hRange i ⟨x, rfl⟩)
  have hL : T.toLinearMap.restrict hW = ∑ i, L i := by
    ext x
    simp only [LinearMap.sum_apply, Submodule.coe_sum]
    exact hsumW x
  have hTraceL (i : Fin N) : LinearMap.trace 𝕜 W (L i) = 1 := by
    let p := traceStep hX i (traceChain hX i)
    have h := finiteRankTrace_on_superspace p.term_finiteRank W (hRange i)
    exact h.symm.trans p.trace_one
  have htr : LinearMap.trace 𝕜 W (T.toLinearMap.restrict hW) = (N : 𝕜) := by
    rw [hL, map_sum]
    simp only [hTraceL, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  have hBound := hB W hW
  rw [htr, RCLike.norm_natCast] at hBound
  exact (not_lt_of_ge hBound) hN

theorem exists_compact_not_mem_square (hX : SectionNineHypotheses 𝕜 X) :
    ∃ T : Operators 𝕜 X, IsCompactOperator T ∧ T ∉ CompactPower 𝕜 X 2 := by
  obtain ⟨T, hCompact, hUnbounded⟩ := exists_compact_invariantTraces_unbounded hX.1
  exact ⟨T, hCompact, fun hT => hUnbounded (invariantTraceBounded_of_mem_compactSquare hX hT)⟩

theorem corollary94 {𝕜 : Type} [RCLike 𝕜] : ScalarPlusNuclear.Corollary94 𝕜 :=
  corollary94_of_compact_not_mem_square fun _ _ _ _ hX => exists_compact_not_mem_square hX

theorem corollary94Real : ScalarPlusNuclear.Corollary94 ℝ := corollary94

theorem corollary94Complex : ScalarPlusNuclear.Corollary94 ℂ := corollary94

end ScalarPlusNuclear.Proofs
