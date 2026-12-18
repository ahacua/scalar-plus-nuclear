import ScalarPlusNuclear.Proofs.PisierRows

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {E H ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype ι]

/-- A sufficiently accurate finite-row approximation of a map into a finite
Hilbert space gives an exact representation with at most twice the row norm. -/
theorem exists_exact_finiteRowsAnalysis (U : E →L[ℝ] H) (f : ι → Dual ℝ E)
    (R : EuclideanSpace ℝ ι →L[ℝ] H) (hR : ‖R‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hf : (∑ i, ‖f i‖ ^ 2) ≤ B ^ 2)
    (herr : ‖U - R.comp (finiteRowsAnalysis f)‖ ≤ B / (1 + Real.sqrt (Module.finrank ℝ H))) :
    ∃ (F : ι ⊕ Fin (Module.finrank ℝ H) → Dual ℝ E)
      (S : EuclideanSpace ℝ (ι ⊕ Fin (Module.finrank ℝ H)) →L[ℝ] H),
      U = S.comp (finiteRowsAnalysis F) ∧ ‖S‖ ≤ 1 ∧ (∑ j, ‖F j‖ ^ 2) ≤ 4 * B ^ 2 := by
  let ν := Fin (Module.finrank ℝ H)
  let D := U - R.comp (finiteRowsAnalysis f)
  let b := stdOrthonormalBasis ℝ H
  let g (i : ν) : Dual ℝ E := (EuclideanSpace.proj i).comp
    (b.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp D)
  have hg (i : ν) : ‖g i‖ ≤ ‖D‖ := by
    refine (g i).opNorm_le_bound (norm_nonneg _) fun x => ?_
    change ‖b.repr (D x) i‖ ≤ _
    exact (PiLp.norm_apply_le _ i).trans (by rw [b.repr.norm_map]; exact D.le_opNorm x)
  have hsqrt : 0 ≤ Real.sqrt (Module.finrank ℝ H) := Real.sqrt_nonneg _
  have hmul : Real.sqrt (Module.finrank ℝ H) * ‖D‖ ≤ B := by
    have hm := (le_div_iff₀ (by positivity : 0 < 1 + Real.sqrt (Module.finrank ℝ H))).mp herr
    change ‖D‖ * (1 + Real.sqrt (Module.finrank ℝ H)) ≤ B at hm
    nlinarith [norm_nonneg D]
  have hrows : (∑ i, ‖g i‖ ^ 2) ≤ B ^ 2 := by
    calc
      _ ≤ ∑ _ : ν, ‖D‖ ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hg i) 2
      _ = (Real.sqrt (Module.finrank ℝ H) * ‖D‖) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_const,
          Finset.card_univ, ν, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := (sq_le_sq₀ (mul_nonneg hsqrt (norm_nonneg _)) hB).mpr hmul
  let c := Real.sqrt 2
  have hc : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc₂ : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let F : (ι ⊕ ν) → Dual ℝ E := fun j => c • Sum.elim f g j
  let e := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : ι ⊕ ν => ℝ)
  let L : EuclideanSpace ℝ (ι ⊕ ν) →ₗ[ℝ] H :=
    ((R.toLinearMap.coprod b.repr.symm.toLinearEquiv.toLinearMap).comp
      (WithLp.linearEquiv 2 ℝ _).toLinearMap).comp e.toLinearEquiv.toLinearMap
  have hL_eval (z : EuclideanSpace ℝ (ι ⊕ ν)) :
      L z = R (e z).fst + b.repr.symm (e z).snd := rfl
  have hL (z : EuclideanSpace ℝ (ι ⊕ ν)) : ‖L z‖ ≤ c * ‖z‖ := by
    rw [hL_eval]
    calc
      _ ≤ ‖R (e z).fst‖ + ‖b.repr.symm (e z).snd‖ := norm_add_le _ _
      _ ≤ ‖(e z).fst‖ + ‖(e z).snd‖ := by
        rw [b.repr.symm.norm_map]
        exact add_le_add ((R.le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hR)) le_rfl
      _ ≤ _ := by
        apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
        rw [mul_pow, hc₂, ← e.norm_map z, WithLp.prod_norm_sq_eq_of_L2]
        nlinarith [sq_nonneg (‖(e z).fst‖ - ‖(e z).snd‖)]
  let S := c⁻¹ • L.mkContinuous c hL
  refine ⟨F,S,?_,?_,?_⟩
  · ext x
    have h₁ : (e (finiteRowsAnalysis F x)).fst = c • finiteRowsAnalysis f x := by
      apply PiLp.ext
      intro i
      rfl
    have h₂ : (e (finiteRowsAnalysis F x)).snd = c • b.repr (D x) := by
      apply PiLp.ext
      intro i
      rfl
    change U x = c⁻¹ • L (finiteRowsAnalysis F x)
    rw [hL_eval, h₁, h₂, map_smul, map_smul, b.repr.symm_apply_apply, ← smul_add,
      inv_smul_smul₀ hc.ne']
    change U x = R (finiteRowsAnalysis f x) + (U x - R (finiteRowsAnalysis f x))
    abel
  · refine S.opNorm_le_bound zero_le_one fun z => ?_
    change ‖c⁻¹ • L z‖ ≤ 1 * ‖z‖
    rw [one_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    exact (mul_le_mul_of_nonneg_left (hL z) (inv_nonneg.mpr hc.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
  · simp only [Fintype.sum_sum_type, F, Sum.elim_inl, Sum.elim_inr, norm_smul,
      Real.norm_of_nonneg hc.le, mul_pow, ← Finset.mul_sum, hc₂]
    linarith

end ScalarPlusNuclear.Proofs
