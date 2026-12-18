import ScalarPlusNuclear.Proofs.LocalQuotientStep

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}

/-- The local quotient chart and the inclusion of its predecessor. -/
structure QuotientChartStep (e : Entry E n) (A : E →ₗᵢ[ℝ] P)
    (B : Hilb ℝ (2 * n) →L[ℝ] P) (η : ℝ) (b : ACBlock e.d) where
  next : Space ℝ
  finite : FiniteDimensional ℝ next.carrier
  I : P →ₗᵢ[ℝ] next.carrier
  quotient : QuotientStep η b
    ((entryMap (I.comp A) e).operator (I.toContinuousLinearMap.comp B))
    (LinearMap.range I.toLinearMap) ⊤

/-- Choose the next chart using its local data and the block prescribed by the run. -/
def quotientChartStep [FiniteDimensional ℝ P] (e : Entry E n)
    (he : e.allowed ⊤) (A : E →ₗᵢ[ℝ] P) (B : Hilb ℝ (2 * n) →L[ℝ] P)
    (hB : ‖B‖ ≤ 1) (b : ACBlock e.d) {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 ≤ η) (hsmall : 2 * η / κ ≤ 1) (hb : b.admissible κ) :
    QuotientChartStep e A B η b :=
  Classical.choice (by
    obtain ⟨Q, I, hQ, hstep⟩ := exists_local_quotient_step e he A B hB b hκ hη hsmall hb
    exact ⟨⟨Q, hQ, I, hstep⟩⟩)

end ScalarPlusNuclear.Proofs
