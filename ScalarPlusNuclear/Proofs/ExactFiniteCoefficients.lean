import ScalarPlusNuclear.Proofs.FiniteCoefficientApproximation
import ScalarPlusNuclear.Proofs.PisierRowsExactification

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

/-- A 2-summing map into a finite Hilbert space factors exactly through a finite
analysis map with square row cost at most four times the squared summing bound. -/
theorem exists_exact_finite_coefficients (U : E →L[ℝ] H) {B : ℝ}
    (hB : 0 < B) (hU : PiTwoBound U B) :
    ∃ (m : ℕ) (f : Fin m → Dual ℝ E) (R : Hilb ℝ m →L[ℝ] H),
      U = R.comp (finiteRowsAnalysis f) ∧ ‖R‖ ≤ 1 ∧ (∑ i, ‖f i‖ ^ 2) ≤ 4 * B ^ 2 := by
  let ε := B / (1 + Real.sqrt (Module.finrank ℝ H))
  have hε : 0 < ε := div_pos hB (by positivity)
  obtain ⟨m, f, R, hR, hf, herr⟩ := exists_finite_coefficient_approximation U hB hU hε
  obtain ⟨F, S, hUS, hS, hF⟩ := exists_exact_finiteRowsAnalysis U f R hR hB.le hf herr
  let I := Fin m ⊕ Fin (Module.finrank ℝ H)
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin I
  let P : Hilb ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ I :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
  let r : Fin n → Dual ℝ E := F ∘ e.symm
  let T := S.comp P.toLinearIsometry.toContinuousLinearMap
  have hrows (x : E) : P (finiteRowsAnalysis r x) = finiteRowsAnalysis F x := by
    apply PiLp.ext
    intro i
    change r (e i) x = F i x
    simp [r]
  refine ⟨n, r, T, ?_, ?_, ?_⟩
  · ext x
    calc
      U x = S (finiteRowsAnalysis F x) := DFunLike.congr_fun hUS x
      _ = T (finiteRowsAnalysis r x) := congrArg S (hrows x).symm
  · exact (S.opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg S)
        P.toLinearIsometry.norm_toContinuousLinearMap_le).trans hS)
  · calc
      (∑ i, ‖r i‖ ^ 2) = ∑ j, ‖F j‖ ^ 2 := Equiv.sum_comp e.symm (fun j => ‖F j‖ ^ 2)
      _ ≤ _ := hF

end ScalarPlusNuclear.Proofs
