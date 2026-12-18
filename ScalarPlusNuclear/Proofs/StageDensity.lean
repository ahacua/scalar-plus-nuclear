import ScalarPlusNuclear.Proofs.Schedule

noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Contractions from a fixed finite Euclidean space can be approximated in operator norm
by contractions with image in a single positive stage. -/
theorem finite_stage_contractions_dense {r : ACRun} (c : Construction r X)
    {d : ℕ} (L : Hilb ℝ d →L[ℝ] X) (hL : ‖L‖ ≤ 1) :
    L ∈ closure {M : Hilb ℝ d →L[ℝ] X | ∃ n, 0 < n ∧ IsContractionInto (c.E n) M} := by
  classical
  have hseq (i : Fin d) := mem_closure_iff_seq_limit.mp (c.dense (L (unitVec ℝ i)))
  choose y hy hlim using hseq
  let A (k : ℕ) : Hilb ℝ d →L[ℝ] X :=
    ∑ i, ContinuousLinearMap.smulRightL ℝ (Hilb ℝ d) X (EuclideanSpace.proj i) (y i k)
  have hA : Tendsto A atTop (𝓝 L) := by
    have hsum := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      (ContinuousLinearMap.smulRightL ℝ (Hilb ℝ d) X (EuclideanSpace.proj i)).continuous.tendsto
        (L (unitVec ℝ i)) |>.comp (hlim i))
    have hrepr :
        (∑ i : Fin d,
          ContinuousLinearMap.smulRightL ℝ (Hilb ℝ d) X (EuclideanSpace.proj i)
            (L (unitVec ℝ i))) = L := by
      ext x
      simp only [sum_apply, ContinuousLinearMap.smulRightL_apply_apply]
      change ∑ i : Fin d, x i • L (unitVec ℝ i) = L x
      have hx : ∑ i : Fin d, x i • unitVec ℝ i = x := by
        simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVec] using
          (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
      simpa only [map_smul, map_sum] using congrArg L hx
    rw [hrepr] at hsum
    exact hsum
  let b (k : ℕ) : ℝ := max ‖A k‖ 1
  have hb : Tendsto b atTop (𝓝 1) := by
    simpa only [b, max_eq_right hL] using
      hA.norm.max (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
  let M (k : ℕ) : Hilb ℝ d →L[ℝ] X := (b k)⁻¹ • A k
  have hM : Tendsto M atTop (𝓝 L) := by
    simpa only [M, Function.comp_apply, inv_one, one_smul] using
      ((tendsto_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).comp hb).smul hA
  refine mem_closure_of_tendsto hM (Eventually.of_forall fun k => ?_)
  have hstage : ∀ i : Fin d, ∃ n : ℕ, y i k ∈ c.E (n + 1) := by
    intro i
    obtain ⟨n, hn, hmem⟩ := hy i k
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ⟨n, hmem⟩
  choose n hn using hstage
  let N := Finset.univ.sup n
  refine ⟨N + 1, Nat.succ_pos _, ?_, ?_⟩
  · have hAk : ‖A k‖ ≤ b k := le_max_left _ _
    have hbk : 0 < b k := zero_lt_one.trans_le (le_max_right _ _)
    calc
      ‖M k‖ = (b k)⁻¹ * ‖A k‖ := norm_smul _ _ |>.trans
        (congrArg (· * ‖A k‖) (Real.norm_of_nonneg (inv_nonneg.mpr hbk.le)))
      _ ≤ (b k)⁻¹ * b k := mul_le_mul_of_nonneg_left hAk (inv_nonneg.mpr hbk.le)
      _ = 1 := inv_mul_cancel₀ hbk.ne'
  · intro u
    change ((b k)⁻¹ • A k) u ∈ c.E (N + 1)
    rw [smul_apply]
    apply Submodule.smul_mem
    simp only [A, sum_apply, ContinuousLinearMap.smulRightL_apply_apply]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (construction_stages_monotone c (Finset.le_sup hi) (hn i))

end ScalarPlusNuclear.Proofs
