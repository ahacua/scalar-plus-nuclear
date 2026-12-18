import ScalarPlusNuclear.Proofs.SparseProjectionTrace
import ScalarPlusNuclear.Proofs.SparseGramCover
import ScalarPlusNuclear.Proofs.BlockSampling

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Matrix InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {n m : ℕ}

/-- A centered estimate for the unit sparse matrices with a common Gram bound. -/
def CenteredSparseProjectionGramBound (U : Matrix (Fin n) (Fin n) ℝ)
    (P D : Matrix (Fin m) (Fin m) ℝ) (σ α ξ : ℝ) : Prop :=
  ∀ E : Matrix (Fin n) (Fin m) ℝ, ‖frobeniusEncode E‖ = 1 →
    (∀ j, ((Finset.univ.filter fun i => E i j ≠ 0).card : ℝ) ≤ σ * n) →
    (∀ x : Fin m → ℝ, ∑ i, (E *ᵥ x) i ^ 2 ≤ ∑ j, (D *ᵥ x) j ^ 2) →
    ⟪frobeniusEncode (U - α • 1), frobeniusEncode (E * P * Eᵀ)⟫_ℝ ≤ ξ

theorem isClosed_centeredSparseProjectionGramBound
    (P D : Matrix (Fin m) (Fin m) ℝ) (σ α ξ : ℝ) :
    IsClosed {U : Matrix (Fin n) (Fin n) ℝ | CenteredSparseProjectionGramBound U P D σ α ξ} := by
  classical
  let SparseGramUnit := {E : Matrix (Fin n) (Fin m) ℝ // ‖frobeniusEncode E‖ = 1 ∧
    (∀ j, ((Finset.univ.filter fun i => E i j ≠ 0).card : ℝ) ≤ σ * n) ∧
    ∀ x : Fin m → ℝ, ∑ i, (E *ᵥ x) i ^ 2 ≤ ∑ j, (D *ᵥ x) j ^ 2}
  have heq : {U : Matrix (Fin n) (Fin n) ℝ | CenteredSparseProjectionGramBound U P D σ α ξ} =
      ⋂ E : SparseGramUnit, {U | ⟪frobeniusEncode (U - α • 1), frobeniusEncode
        (E.val * P * E.valᵀ)⟫_ℝ ≤ ξ} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h E => h E.val E.property.1 E.property.2.1 E.property.2.2,
      fun h E hE hEs hED => h ⟨E, hE, hEs, hED⟩⟩
  rw [heq]
  exact isClosed_iInter fun E => isClosed_le
    ((continuous_frobeniusEncode.comp (continuous_id.sub continuous_const)).inner continuous_const)
    continuous_const

/-- For a fixed column count, the probability estimate need only be proved for
families with a common bounded Gram upper bound. -/
theorem tendsto_measure_bad_centeredSparseProjectionBound_of_gram
    (hm : 0 < m) (P : Matrix (Fin m) (Fin m) ℝ) {σ ξ : ℝ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {dim : ℕ → ℕ}
    (μ : ∀ n, Measure (Ω n)) (U : ∀ n, Ω n → Matrix (Fin (dim n)) (Fin (dim n)) ℝ)
    (α : ℕ → ℝ)
    (hGram : ∀ D : Matrix (Fin m) (Fin m) ℝ, ‖frobeniusEncode D‖ ^ 2 ≤ 2 →
      Tendsto (fun n => μ n {ω | ¬ CenteredSparseProjectionGramBound (U n ω) P D σ (α n) ξ})
        atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ¬ CenteredSparseProjectionBound (U n ω) P σ (α n) ξ})
      atTop (𝓝 0) := by
  classical
  obtain ⟨Q, hQ, hcover⟩ := exists_finite_gram_cover hm
  let bad (n : ℕ) (D : Q) : Set (Ω n) := {ω |
    ¬ CenteredSparseProjectionGramBound (U n ω) P D.val σ (α n) ξ}
  have hsum : Tendsto (fun n => ∑ D : Q, μ n (bad n D)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun D : Q => fun _ => hGram D.val (hQ _ D.property))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) ?_
  intro n
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le (μ n) (bad n))
  intro ω hω
  by_contra hNot
  apply hω
  intro E hE hEs
  obtain ⟨D, hDQ, hED⟩ := hcover (dim n) E hE.le
  have hGood : CenteredSparseProjectionGramBound (U n ω) P D σ (α n) ξ := by
    by_contra hb
    exact hNot (Set.mem_iUnion.mpr ⟨⟨D, hDQ⟩, hb⟩)
  exact hGood E hE hEs hED

theorem tendsto_measure_bad_sparseColumnProjectionUpper_of_centered
    (Q : Submodule ℝ (Hilb ℝ m)) {σ α₀ ξ : ℝ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {dim : ℕ → ℕ}
    (μ : ∀ n, Measure (Ω n)) (V : ∀ n, Ω n → Submodule ℝ (Hilb ℝ (dim n)))
    (α : ℕ → ℝ) (hα : ∀ᶠ n in atTop, α n ≤ α₀)
    (hCentered : Tendsto (fun n => μ n {ω | ¬ CenteredSparseProjectionBound
      (submoduleProjectionMatrix (V n ω)) (submoduleProjectionMatrix Q) σ (α n) ξ}) atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ¬ SparseColumnProjectionUpper (V n ω) Q σ α₀ ξ})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCentered
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hα] with n hn
  apply measure_mono
  intro ω hω hc
  have hg := sparseColumnProjectionUpper_of_centeredSparseProjectionBound (V n ω) Q hc
  exact hω fun E hE => (hg E hE).trans (add_le_add
    (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) le_rfl)

end ScalarPlusNuclear.Proofs
