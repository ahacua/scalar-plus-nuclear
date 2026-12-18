import ScalarPlusNuclear.Proofs.ConstructQuotient
import ScalarPlusNuclear.Proofs.ConstructionTransport

noncomputable section

namespace ScalarPlusNuclear.Proofs

theorem exists_construction_scale (r : ACRun) :
    ∃ η : ℝ, 0 < η ∧ (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2 ∧ 2 * η / r.κ ≤ 1 := by
  let η := r.κ / (4 * (1 + r.M))
  have hM : 0 < 1 + r.M := by linarith [r.M_ge]
  have hη : 0 < η := div_pos r.κ_pos (mul_pos (by norm_num) hM)
  have hbound : (1 + r.M) * (2 * η / r.κ) = 1 / 2 := by
    dsimp [η]
    field_simp [r.κ_pos.ne', hM.ne']
    norm_num
  refine ⟨η, hη, hbound.le, ?_⟩
  have hM' : 0 ≤ r.M := by linarith [r.M_ge]
  have hp : 0 ≤ 2 * η / r.κ := div_nonneg (by positivity) r.κ_pos.le
  nlinarith [mul_nonneg hM' hp]

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A listed contraction or graph yields a map of norm at most two. -/
theorem entryMap_operator_norm_le_two {n : ℕ} (e : Entry E n)
    (he : e.allowed ⊤) (A : E →ₗᵢ[ℝ] P)
    (B : Hilb ℝ (2 * n) →L[ℝ] P) (hB : ‖B‖ ≤ 1) :
    ‖(entryMap A e).operator B‖ ≤ 2 := by
  obtain ⟨d, D, U⟩ := e
  cases U with
  | none =>
    change 0 < d ∧ d ≤ n ∧ IsContractionInto ⊤ D at he
    change ‖A.toContinuousLinearMap.comp D‖ ≤ 2
    rw [A.norm_toContinuousLinearMap_comp]
    exact he.2.2.1.trans (by norm_num)
  | some U =>
    change GraphPair (n := n) ⊤ D U at he
    obtain ⟨_, _, hD, hU⟩ := he
    have hU' : ‖U‖ ≤ 1 := U.opNorm_le_bound (by norm_num) (fun x => by rw [hU, one_mul])
    have hBU : ‖B.comp U‖ ≤ 1 := by
      calc
        _ ≤ ‖B‖ * ‖U‖ := B.opNorm_comp_le U
        _ ≤ 1 * 1 := mul_le_mul hB hU' (norm_nonneg U) zero_le_one
        _ = 1 := one_mul 1
    change ‖A.toContinuousLinearMap.comp D + B.comp U‖ ≤ 2
    calc
      _ ≤ ‖A.toContinuousLinearMap.comp D‖ + ‖B.comp U‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (A.norm_toContinuousLinearMap_comp.trans_le hD.1) hBU
      _ = 2 := by norm_num

/-- Realize the next space when the entry's maps have been transported into the current chart. -/
theorem exists_local_quotient_step [FiniteDimensional ℝ P] {n : ℕ} (e : Entry E n)
    (he : e.allowed ⊤) (A : E →ₗᵢ[ℝ] P)
    (B : Hilb ℝ (2 * n) →L[ℝ] P) (hB : ‖B‖ ≤ 1)
    (b : ACBlock e.d) {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 ≤ η) (hsmall : 2 * η / κ ≤ 1) (hb : b.admissible κ) :
    ∃ (Q : Space ℝ) (I : P →ₗᵢ[ℝ] Q.carrier), FiniteDimensional ℝ Q.carrier ∧
      QuotientStep η b
        ((entryMap (I.comp A) e).operator (I.toContinuousLinearMap.comp B))
        (LinearMap.range I.toLinearMap) ⊤ := by
  obtain ⟨Q, I, hQ, hs⟩ := exists_quotient_step b ((entryMap A e).operator B)
    (entryMap_operator_norm_le_two e he A B hB) hκ hη hsmall hb
  have hcomp :
      (entryMap (I.comp A) e).operator (I.toContinuousLinearMap.comp B) =
        I.toContinuousLinearMap.comp ((entryMap A e).operator B) :=
    entryMap_operator I (entryMap A e) B
  exact ⟨Q, I, hQ, hcomp.symm ▸ hs⟩

end ScalarPlusNuclear.Proofs
