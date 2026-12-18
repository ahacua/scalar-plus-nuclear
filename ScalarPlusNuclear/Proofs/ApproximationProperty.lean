import ScalarPlusNuclear.Proofs.FiniteRankCommutators
import ScalarPlusNuclear.Proofs.NuclearBound
import ScalarPlusNuclear.Proofs.ProjectionEstimates

noncomputable section

open Set Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

theorem exists_finiteRank_approximation_of_cap (hX : SectionNineHypotheses 𝕜 X)
    (hCAP : HasCompactApproximationProperty 𝕜 X) {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) : ∃ R : Operators 𝕜 X, IsFiniteRank R ∧ ∀ x ∈ K, ‖R x - x‖ < ε := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let B := max M 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right M 1)
  have hBK (x : X) (hx : x ∈ K) : ‖x‖ ≤ B := (hM x hx).trans (le_max_left _ _)
  obtain ⟨T, hT, hTK⟩ := hCAP K hK (ε / 2) (by positivity)
  have happ := (compact_approximable_nuclear hX T).1.2 hT
  obtain ⟨R, hR, hdist⟩ := Metric.mem_closure_iff.mp happ ((ε / 2) / B) (by positivity)
  refine ⟨R, hR, fun x hx => ?_⟩
  have hd : ‖R - T‖ < (ε / 2) / B := by
    rw [norm_sub_rev]
    simpa only [dist_eq_norm] using hdist
  have hOp : ‖(R - T) x‖ < ε / 2 := calc
    _ ≤ ‖R - T‖ * ‖x‖ := (R - T).le_opNorm x
    _ ≤ ‖R - T‖ * B := mul_le_mul_of_nonneg_left (hBK x hx) (norm_nonneg _)
    _ < _ := (lt_div_iff₀ hB).mp hd
  calc
    ‖R x - x‖ = ‖(R - T) x + (T x - x)‖ := by rw [sub_apply]; congr 1; abel
    _ ≤ ‖(R - T) x‖ + ‖T x - x‖ := norm_add_le _ _
    _ < _ := by linarith [hTK x hx]

theorem finiteRankTrace_eq_tsum_of_cap (hX : SectionNineHypotheses 𝕜 X)
    (hCAP : HasCompactApproximationProperty 𝕜 X) {T : Operators 𝕜 X} (hT : IsFiniteRank T)
    {f : ℕ → Dual 𝕜 X} {y : ℕ → X} (h : Represents T f y) :
    FiniteRankTrace T hT = ∑' n, f n (y n) := by
  obtain ⟨g, z, hg, hz, hterms, hdiag⟩ := represents_rescale h
  obtain ⟨n, a, b, hfinite⟩ := isFiniteRank_exists_sum_smulRight hT
  let K := (insert 0 (range z)) ∪ range b
  have hK : IsCompact K := hz.isCompact_insert_range.union (finite_range b).isCompact
  have hzK (i : ℕ) : z i ∈ K := Or.inl (mem_insert_of_mem _ (mem_range_self i))
  have hbK (i : Fin n) : b i ∈ K := Or.inr (mem_range_self i)
  let B := (∑' i, ‖g i‖) + ∑ i, ‖a i‖
  have hB : 0 ≤ B := add_nonneg (tsum_nonneg fun _ => norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  apply eq_of_norm_sub_le_zero
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (1 + B)
  have hδ : 0 < δ := by positivity
  obtain ⟨R, hR, happrox⟩ := exists_finiteRank_approximation_of_cap hX hCAP hK hδ
  have hsum : HasSum (fun i => g i (R (z i))) (compressionTrace R hR T) := by
    apply ((compressionTrace R hR).hasSum h.2).congr_fun
    intro i
    rw [← hterms, compressionTrace_rankOne]
  have horig : Summable (fun i => f i (y i)) :=
    h.1.of_norm_bounded (fun i => (f i).le_opNorm (y i))
  have hsumNorm : ‖compressionTrace R hR T - ∑' i, f i (y i)‖ ≤ (∑' i, ‖g i‖) * δ := by
    apply (hsum.sub horig.hasSum).norm_le_of_bounded (hg.hasSum.mul_right δ)
    intro i
    rw [← hdiag i, ← map_sub]
    exact ((g i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (happrox _ (hzK i)).le (norm_nonneg _))
  have hfiniteApprox : compressionTrace R hR T = ∑ i, a i (R (b i)) := by
    rw [hfinite, map_sum]
    simp only [compressionTrace_rankOne]
  have hfiniteNorm : ‖FiniteRankTrace T hT - compressionTrace R hR T‖ ≤ (∑ i, ‖a i‖) * δ := by
    rw [finiteRankTrace_sum_smulRight hT a b hfinite, hfiniteApprox,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    apply norm_sum_le_of_le
    intro i _
    rw [← map_sub]
    have hdiff : ‖b i - R (b i)‖ ≤ δ := by rw [norm_sub_rev]; exact (happrox _ (hbK i)).le
    exact ((a i).le_opNorm _).trans (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _))
  calc
    ‖FiniteRankTrace T hT - ∑' i, f i (y i)‖ =
        ‖(FiniteRankTrace T hT - compressionTrace R hR T) +
          (compressionTrace R hR T - ∑' i, f i (y i))‖ := by congr 1; abel
    _ ≤ ‖FiniteRankTrace T hT - compressionTrace R hR T‖ +
          ‖compressionTrace R hR T - ∑' i, f i (y i)‖ := norm_add_le _ _
    _ ≤ (∑ i, ‖a i‖) * δ + (∑' i, ‖g i‖) * δ := add_le_add hfiniteNorm hsumNorm
    _ = B * δ := by dsimp [B]; ring
    _ ≤ 0 + ε := by
      have h : (1 + B) * δ = ε := by
        dsimp [δ]
        field_simp
      linarith

theorem finiteRankTrace_norm_le_of_cap (hX : SectionNineHypotheses 𝕜 X)
    (hCAP : HasCompactApproximationProperty 𝕜 X) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Operators 𝕜 X) (hT : IsFiniteRank T),
      ‖FiniteRankTrace T hT‖ ≤ C * ‖T‖ := by
  obtain ⟨C, hC, hBound⟩ := uniform_nuclearBound_of_compact hX
  refine ⟨C, hC, fun T hT => ?_⟩
  have h := (hBound T (isFiniteRank_isCompactOperator hT)).2
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨f, y, hRep, hcost⟩ := h ε hε
  rw [finiteRankTrace_eq_tsum_of_cap hX hCAP hT hRep]
  exact ((hRep.1.of_norm_bounded (fun i => (f i).le_opNorm (y i))).hasSum.norm_le_of_bounded
    hRep.1.hasSum (fun i => (f i).le_opNorm (y i))).trans hcost.le

theorem not_cap_of_unbounded_trace_ratio (hX : SectionNineHypotheses 𝕜 X)
    (hRatio : ∀ C : ℝ, 0 < C → ∃ (T : Operators 𝕜 X) (hT : IsFiniteRank T),
      C * ‖T‖ < ‖FiniteRankTrace T hT‖) : ¬ HasCompactApproximationProperty 𝕜 X := by
  intro hCAP
  obtain ⟨C, hC, hbound⟩ := finiteRankTrace_norm_le_of_cap hX hCAP
  obtain ⟨T, hT, hcontr⟩ := hRatio C hC
  exact (not_lt_of_ge (hbound T hT)) hcontr

omit [CompleteSpace X] in
/-- Boundedness of the finite-rank trace forces a 2-summing bound for the identity. -/
theorem piTwoBound_identity_of_trace_bound {C : ℝ} (hC : 0 ≤ C)
    (htrace : ∀ (T : Operators 𝕜 X) (hT : IsFiniteRank T), ‖FiniteRankTrace T hT‖ ≤ C * ‖T‖) :
    PiTwoBound (ContinuousLinearMap.id 𝕜 X) C := by
  classical
  refine ⟨hC, fun d L hL => ?_⟩
  let y (i : Fin d) := L (unitVec 𝕜 i)
  let s := Real.sqrt (∑ i, ‖y i‖ ^ 2)
  change s ≤ C
  by_cases hs : s = 0
  · rwa [hs]
  have hspos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
  have hsq : s ^ 2 = ∑ i, ‖y i‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  choose g hgNorm hgVal using fun i : Fin d => exists_dual_vector'' 𝕜 (y i)
  let q (i : Fin d) : ℝ := ‖y i‖ / s
  have hq : ∀ i, 0 ≤ q i := fun i => div_nonneg (norm_nonneg _) hspos.le
  have hqSq : ∑ i, (q i) ^ 2 = 1 := by
    simp only [q, div_pow, ← Finset.sum_div, ← hsq, div_self (pow_ne_zero _ hs)]
  let f (i : Fin d) : Dual 𝕜 X := (q i : 𝕜) • g i
  let F : X →L[𝕜] Hilb 𝕜 d := ∑ i, (f i).smulRight (unitVec 𝕜 i)
  have hF_apply (x : X) (i : Fin d) : (F x) i = f i x := by
    simp [F, unitVec, EuclideanSpace.single, Pi.single_apply, mul_ite]
  have hf (i : Fin d) (x : X) : ‖f i x‖ ≤ q i * ‖x‖ := by
    have hgi := (g i).le_opNorm x
    have hgi' := hgi.trans (mul_le_of_le_one_left (norm_nonneg x) (hgNorm i))
    change ‖(q i : 𝕜) * g i x‖ ≤ q i * ‖x‖
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hq i)]
    exact mul_le_mul_of_nonneg_left hgi' (hq i)
  have hF : ‖F‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [hF_apply]
    calc
      _ ≤ ∑ i, (q i * ‖x‖) ^ 2 := Finset.sum_le_sum fun i _ => by gcongr; exact hf i x
      _ = _ := by simp only [mul_pow, ← Finset.sum_mul, hqSq, one_mul]
  let T := L.comp F
  have hT : T = ∑ i, (f i).smulRight (y i) := by
    ext x
    simp [T, F, y, sum_apply, map_sum, map_smul]
  have hTRank : IsFiniteRank T := hT ▸ isFiniteRank_sum_smulRight Finset.univ f y
  have hTnorm : ‖T‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa only [one_mul] using mul_le_mul hL hF (norm_nonneg _) zero_le_one)
  have hTr : FiniteRankTrace T hTRank = (s : 𝕜) := by
    rw [finiteRankTrace_sum_smulRight hTRank f y hT]
    have hterm (i : Fin d) : f i (y i) = (‖y i‖ ^ 2 / s : ℝ) := by
      change (q i : 𝕜) * g i (y i) = _
      rw [hgVal, ← RCLike.ofReal_mul]
      congr 1
      change ‖y i‖ / s * ‖y i‖ = ‖y i‖ ^ 2 / s
      ring
    simp only [hterm, ← RCLike.ofReal_sum, ← Finset.sum_div]
    rw [← hsq, sq, mul_div_cancel_right₀ _ hs]
  have hb := htrace T hTRank
  rw [hTr, RCLike.norm_ofReal, abs_of_nonneg hspos.le] at hb
  exact hb.trans (mul_le_of_le_one_right hC hTnorm)

end ScalarPlusNuclear.Proofs
