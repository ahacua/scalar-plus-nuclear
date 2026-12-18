import ScalarPlusNuclear.Proofs.BlockMatrixExtension
import ScalarPlusNuclear.Proofs.SparseProjectionMasks

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace ScalarPlusNuclear.Proofs

theorem tendsto_measure_bad_deletionSparseLower_of_sparseColumnProjectionUpper
    {m : ℕ} (hm : 0 < m) (W : Submodule ℝ (Hilb ℝ m))
    {c β δ γ α ξ σ : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hδ₀ : 0 ≤ δ)
    (hβ : Real.sqrt β ≤ c / 2) (hδ : Real.sqrt δ ≤ c / 4) (hσ : δ + β ≤ σ)
    (hα : α ≤ 1) (hξ : ξ ≤ 1 - α) (hγ₀ : 0 ≤ γ)
    (hγ : γ ^ 2 ≤ (1 - α) * (c / 8) ^ 2 - ξ) (hW : EuclideanKashin c W)
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {dim : ∀ n, Ω n → ℕ}
    (μ : ∀ n, Measure (Ω n)) (V : ∀ n ω, Submodule ℝ (Hilb ℝ (dim n ω)))
    (hUpper : ∀ t : Finset (Fin m), Tendsto (fun n => μ n {ω |
      ¬ SparseColumnProjectionUpper (V n ω) (maskedSubmodule t W)ᗮ σ α ξ}) atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ¬ DeletionSparseLower (V n ω) W β δ γ}) atTop (𝓝 0) := by
  classical
  let bad (n : ℕ) (t : Finset (Fin m)) : Set (Ω n) := {ω |
    ¬ SparseColumnProjectionUpper (V n ω) (maskedSubmodule t W)ᗮ σ α ξ}
  have hsum : Tendsto (fun n => ∑ t, μ n (bad n t)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun t _ => hUpper t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) ?_
  intro n
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le (μ n) (bad n))
  intro ω hω
  by_contra hOutside
  have hAll (t : Finset (Fin m)) :
      SparseColumnProjectionUpper (V n ω) (maskedSubmodule t W)ᗮ σ α ξ := by
    by_contra ht
    exact hOutside (Set.mem_iUnion.mpr ⟨t, ht⟩)
  exact hω (deletionSparseLower_of_sparseColumnProjectionUpper hm _ W hc hc₁ hδ₀
    hβ hδ hσ hα hξ hγ₀ hγ hW (fun t _ => hAll t))

/-- One choice of deletion, sparsity and extension constants from a
full-space sparsity threshold and the block Kashin constant. -/
theorem exists_sparse_block_thresholds {κ σ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hσ : 0 < σ) :
    ∃ β δ γ M : ℝ, 0 < β ∧ 0 < δ ∧ 0 < γ ∧ 1 ≤ M ∧ δ + β ≤ σ ∧
      Real.sqrt β ≤ κ / 2 ∧ Real.sqrt δ ≤ κ / 4 ∧
      (κ / 8) ^ 2 / 6 ≤ 1 - (2 / 3 : ℝ) ∧
      γ ^ 2 ≤ (1 - (2 / 3 : ℝ)) * (κ / 8) ^ 2 - (κ / 8) ^ 2 / 6 ∧
      (∀ {d e : ℕ} (b : ACBlock d) (a : ACBlock e),
        BlockInvariant κ b → BlockInvariant κ a →
        DeletionSparseLower (euclideanSubmodule b.S) (euclideanSubmodule a.V) β δ γ →
        DeletionSparseLower (euclideanSubmodule b.V) (euclideanSubmodule a.R) β δ γ →
        ACBlock.extension b.S a.R M ∧ ACBlock.extension b.V a.V M) := by
  obtain ⟨β, hβ, hβσ, hβ₁, hβκ, _, hbudget⟩ :=
    exists_small_matrix_deletion_fraction hκ hκ (half_pos hσ)
  let δ := min (σ / 2) ((κ / 4) ^ 2)
  let ξ := (κ / 8) ^ 2 / 6
  let γ := Real.sqrt ξ
  have hδ : 0 < δ := lt_min (half_pos hσ) (sq_pos_of_pos (by positivity))
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hγ : 0 < γ := Real.sqrt_pos.mpr hξ
  have hγsq : γ ^ 2 = ξ := Real.sq_sqrt hξ.le
  have hδσ : δ + β ≤ σ := by
    linarith [min_le_left (σ / 2) ((κ / 4) ^ 2)]
  have hδκ : Real.sqrt δ ≤ κ / 4 := by
    exact (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  have hξ₁ : ξ ≤ 1 - (2 / 3 : ℝ) := by
    have hk : (κ / 8) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    dsimp [ξ]
    linarith
  have hγ₁ : γ ^ 2 ≤ (1 - (2 / 3 : ℝ)) * (κ / 8) ^ 2 - ξ := by
    unfold ξ at hγsq ⊢
    rw [hγsq]
    exact le_of_eq (by ring)
  obtain ⟨M, hM, h⟩ := uniform_block_extensions_of_deletionSparseLower
    hκ hβ hβ₁ hβκ hδ hγ hbudget
  exact ⟨β, δ, γ, M, hβ, hδ, hγ, hM, hδσ, hβκ, hδκ, hξ₁, hγ₁, h⟩

/-- Kashin, row and sparse projection estimates on a common family of samples
give the recursive block statement. The right projection is held fixed in each
probability limit and may be chosen separately for each earlier block. -/
theorem lemma21_of_sparse_projection_sampling {κ σ : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hσ : 0 < σ)
    {Ω : ℕ → ℕ → Type} [∀ d n, MeasurableSpace (Ω d n)]
    (μ : ∀ d n, Measure (Ω d n)) [∀ d n, IsProbabilityMeasure (μ d n)]
    (block : ∀ d n, Ω d n → ACBlock d)
    (hKashin : ∀ d, 0 < d → Tendsto (fun n => μ d n
      {ω | ¬ BlockInvariant κ (block d n ω)}) atTop (𝓝 0))
    (hRows : ∀ d, 0 < d → ∀ j, Tendsto (fun n => μ d n
      {ω | ¬ RowError (block d n ω) j}) atTop (𝓝 0))
    (hUpper : ∀ d, 0 < d → ∀ {m : ℕ}, 0 < m → ∀ Q : Submodule ℝ (Hilb ℝ m),
      Tendsto (fun n => μ d n {ω | ¬ SparseColumnProjectionUpper
        (euclideanSubmodule (block d n ω).S) Q σ (2 / 3) ((κ / 8) ^ 2 / 6)}) atTop (𝓝 0) ∧
      Tendsto (fun n => μ d n {ω | ¬ SparseColumnProjectionUpper
        (euclideanSubmodule (block d n ω).V) Q σ (2 / 3) ((κ / 8) ^ 2 / 6)}) atTop (𝓝 0)) :
    Lemma21 := by
  obtain ⟨β, δ, γ, M, _, hδ, hγ, hM, hσ', hβκ, hδκ, hξ, hγ', hExt⟩ :=
    exists_sparse_block_thresholds hκ hκ₁ hσ
  apply lemma21_of_oneBlockExistence hκ hM
  intro past previous hPrevious d hd
  refine exists_block_of_sparse_failure_probabilities hExt previous hPrevious (μ d) (block d)
    (hKashin d hd) (hRows d hd past.length) ?_ ?_
  · intro i
    let a := previous i
    have haV := (euclideanBlock_Kashin a (hPrevious i)).1
    exact tendsto_measure_bad_deletionSparseLower_of_sparseColumnProjectionUpper
      a.positive (euclideanSubmodule a.V) hκ hκ₁ hδ.le hβκ hδκ hσ' (by norm_num) hξ hγ.le hγ'
      haV (μ d) (fun n ω => euclideanSubmodule (block d n ω).S)
      (fun t => (hUpper d hd a.positive (maskedSubmodule t (euclideanSubmodule a.V))ᗮ).1)
  · intro i
    let a := previous i
    have haR := (euclideanBlock_Kashin a (hPrevious i)).2.2
    exact tendsto_measure_bad_deletionSparseLower_of_sparseColumnProjectionUpper
      a.positive (euclideanSubmodule a.R) hκ hκ₁ hδ.le hβκ hδκ hσ' (by norm_num) hξ hγ.le hγ'
      haR (μ d) (fun n ω => euclideanSubmodule (block d n ω).V)
      (fun t => (hUpper d hd a.positive (maskedSubmodule t (euclideanSubmodule a.R))ᗮ).2)

end ScalarPlusNuclear.Proofs
