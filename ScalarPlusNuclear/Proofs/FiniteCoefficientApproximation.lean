import ScalarPlusNuclear.Proofs.PietschCellCoefficients
import ScalarPlusNuclear.Proofs.TablePartition
import ScalarPlusNuclear.Proofs.HilbertDomination
import ScalarPlusNuclear.Proofs.HilbertProjectionApproximation
import ScalarPlusNuclear.Proofs.OrthogonalSynthesis
import ScalarPlusNuclear.Proofs.PisierRows

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

private theorem indicator_sum_one {ι : Type} [Fintype ι] (cell : ι → Set (UnitDual E))
    (hd : Pairwise (fun i j => Disjoint (cell i) (cell j))) (hcover : (⋃ i, cell i) = Set.univ) :
    (∑ i, tableIndicator (cell i)) = 1 := by
  classical
  ext f
  have hf : f ∈ ⋃ i, cell i := by rw [hcover]; exact Set.mem_univ _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · change (cell i).indicator (fun _ => (1 : ℝ)) f = (1 : DualBallTable E) f
    simp [hi, lp.infty_coeFn_one]
  · intro j _ hij
    change (cell j).indicator (fun _ => (1 : ℝ)) f = 0
    have hj : f ∉ cell j := fun hj => Set.disjoint_left.mp (hd hij.symm) hi hj
    simp [hj]
  · simp

/-- A finite-rank 2-summing analysis map is approximable with square-summable
finite coefficients at its given summing bound. -/
theorem exists_finite_coefficient_approximation (S : E →L[ℝ] H) {B ε : ℝ}
    (hB : 0 < B) (hS : PiTwoBound S B) (hε : 0 < ε) :
    ∃ (m : ℕ) (f : Fin m → Dual ℝ E) (V : Hilb ℝ m →L[ℝ] H),
      ‖V‖ ≤ 1 ∧ (∑ i, ‖f i‖ ^ 2) ≤ B ^ 2 ∧
      ‖S - V.comp (finiteRowsAnalysis f)‖ ≤ ε := by
  classical
  obtain ⟨q, hq, hdom⟩ := exists_dominating_tableGram hB hS
  obtain ⟨K, J, hdense, hJnorm, hJ⟩ := exists_hilbert_of_gram (tableGrams_subset hq)
  let A := J.comp (evaluationTable (E := E))
  have hA (x : E) : ‖A x‖ ≤ ‖x‖ := by
    change ‖J (evaluationTable x)‖ ≤ ‖x‖
    have he : ‖evaluationTable x‖ ≤ ‖x‖ := lp.norm_le_of_forall_le (norm_nonneg _) fun f => by
      change ‖f.val x‖ ≤ ‖x‖
      simpa only [one_mul] using f.val.le_of_opNorm_le (mem_closedBall_zero_iff.mp f.prop) x
    exact (J.le_of_opNorm_le hJnorm (evaluationTable x)).trans (by simpa only [one_mul] using he)
  have hbound (x : E) : ‖S x‖ ≤ B * ‖A x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB.le (norm_nonneg _))).mp
    rw [mul_pow, norm_sq_eq_re_inner (𝕜 := ℝ) (A x)]
    exact (hdom x).trans_eq (congrArg (B ^ 2 * ·) (hJ (evaluationTable x) (evaluationTable x)).symm)
  obtain ⟨R, hR, hRA⟩ := exists_factor_through_hilbert_of_norm_le A S hB.le hbound
  let d := Module.finrank ℝ H
  let b := stdOrthonormalBasis ℝ H
  let η := ε / (1 + Real.sqrt (d : ℝ))
  have hη : 0 < η := div_pos hε (by positivity)
  have happrox (i : Fin d) : ∃ a : DualBallTable E, ‖R.adjoint (b i) - J a‖ < η / 2 := by
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hdense (R.adjoint (b i)) (η / 2) (by positivity)
    exact ⟨a, by simpa [dist_eq_norm, norm_sub_rev] using ha⟩
  choose a ha using happrox
  obtain ⟨m, cell, c, _, hcell, hcover, hc⟩ := exists_tablePartition a (by positivity : 0 < η / 2)
  let W := cellSpan J cell
  have hW (i : Fin d) : ∃ w : W, ‖R.adjoint (b i) - (w : K.carrier)‖ ≤ η := by
    let y := ∑ j, c i j • tableIndicator (cell j)
    have hy : J y ∈ W := by
      simp only [y, map_sum, map_smul]
      exact W.sum_mem fun j _ => W.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
    refine ⟨⟨J y, hy⟩, ?_⟩
    have hdist : ‖J (a i) - J y‖ ≤ η / 2 := by
      rw [← map_sub]
      exact (J.le_of_opNorm_le hJnorm _).trans (by rw [one_mul]; exact hc i)
    calc
      _ = ‖(R.adjoint (b i) - J (a i)) + (J (a i) - J y)‖ := by congr 1; abel
      _ ≤ ‖R.adjoint (b i) - J (a i)‖ + ‖J (a i) - J y‖ := norm_add_le _ _
      _ ≤ η := by linarith [(ha i).le]
  have hRapprox := norm_sub_comp_starProjection_le_of_approx R b W hη.le hW
  have hcap : Real.sqrt (Fintype.card (Fin d) : ℝ) * η ≤ ε := by
    simp only [Fintype.card_fin]
    dsimp only [η]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  let u := normalizedCellVectors J cell
  have hu : Pairwise fun i j => ⟪u i, u j⟫_ℝ = 0 := by
    intro i j hij
    change ⟪‖cellVectors J cell i‖⁻¹ • cellVectors J cell i,
      ‖cellVectors J cell j‖⁻¹ • cellVectors J cell j⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, cellVectors_orthogonal J cell hcell hq hJ hij]
    simp
  have huNorm (i : Fin m) : ‖u i‖ ≤ 1 := by
    change ‖‖cellVectors J cell i‖⁻¹ • cellVectors J cell i‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases hi : ‖cellVectors J cell i‖ = 0
    · simp [hi]
    · rw [inv_mul_cancel₀ hi]
  let T := orthogonalSynthesis u
  have hT := orthogonalSynthesis_norm_le u hu huNorm
  let f := fun i => B • cellCoefficients J cell i
  let V := (B⁻¹ • R).comp T
  refine ⟨m, f, V, ?_, ?_, ?_⟩
  · apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    have hr : ‖B⁻¹ • R‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)]
      exact (inv_mul_le_iff₀ hB).mpr (by simpa using hR)
    exact (mul_le_mul hr hT (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · simp only [f, norm_smul, Real.norm_of_nonneg hB.le, mul_pow, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (cellCoefficients_cost J cell hcell
      (indicator_sum_one cell hcell hcover) hq hJ)
  · have hrows (x : E) : finiteRowsAnalysis f x = B • finiteRowsAnalysis (cellCoefficients J cell) x := by
      ext i
      simp only [finiteRowsAnalysis_eval, f, smul_apply, smul_eq_mul, PiLp.smul_apply]
    have happ : V.comp (finiteRowsAnalysis f) = (R.comp W.starProjection).comp A := by
      ext x
      simp only [V, ContinuousLinearMap.comp_apply, hrows, map_smul, smul_apply, smul_smul,
        mul_inv_cancel₀ hB.ne', one_smul]
      change R (orthogonalSynthesis u (finiteRowsAnalysis (cellCoefficients J cell) x)) =
        R ((cellSpan J cell).starProjection (A x))
      rw [orthogonalSynthesis_apply, cellStarProjection_eq_sum J cell hcell hq hJ]
      rfl
    have heq : S - V.comp (finiteRowsAnalysis f) = (R - R.comp W.starProjection).comp A := by
      rw [happ, ← hRA]
      rfl
    rw [heq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (A.opNorm_le_bound zero_le_one fun x => by
        simpa only [one_mul] using hA x)).trans (hRapprox.trans hcap))

end ScalarPlusNuclear.Proofs
