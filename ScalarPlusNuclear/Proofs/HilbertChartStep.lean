import ScalarPlusNuclear.Proofs.ConstructQuotient
import ScalarPlusNuclear.Proofs.StageLists

noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- The Hilbert addition at the start of a stage, together with the list born there. -/
structure HilbertChartStep (A : Space ℝ) (n : ℕ) where
  next : Space ℝ
  finite : FiniteDimensional ℝ next.carrier
  I : A.carrier →ₗᵢ[ℝ] next.carrier
  J : Hilb ℝ (2 * n) →L[ℝ] next.carrier
  norm_J : ‖J‖ ≤ 1
  sum : ∀ x h, ‖I x + J h‖ = ‖x‖ + ‖h‖
  spans : LinearMap.range I.toLinearMap ⊔ LinearMap.range J.toLinearMap = ⊤
  entries : ℕ → Entry A.carrier n
  lists : StageList ⊤ entries
  dimensions : ∀ k, (entries k).d = stageListDimension n k

theorem exists_hilbert_chart_step (A : Space ℝ) [FiniteDimensional ℝ A.carrier]
    {n : ℕ} (hn : 0 < n) : Nonempty (HilbertChartStep A n) := by
  obtain ⟨B, I, J, hB, hspan, hsum⟩ := exists_hilbert_sum (E := A.carrier) (2 * n)
  obtain ⟨l, hl, hd⟩ := exists_stage_list_with_dimensions
    (⊤ : Submodule ℝ A.carrier) n hn
  exact ⟨⟨B, hB, I, J.toContinuousLinearMap, J.norm_toContinuousLinearMap_le,
    hsum, hspan, l, hl, hd⟩⟩

/-- Choose the step using only the birth chart and its stage number. -/
def hilbertChartStep (A : Space ℝ) (hA : FiniteDimensional ℝ A.carrier)
    {n : ℕ} (hn : 0 < n) : HilbertChartStep A n :=
  let _ := hA
  Classical.choice (exists_hilbert_chart_step A hn)

end ScalarPlusNuclear.Proofs
