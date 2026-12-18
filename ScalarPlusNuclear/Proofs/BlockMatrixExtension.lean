import ScalarPlusNuclear.Proofs.BlockSampling
import ScalarPlusNuclear.Proofs.MatrixSparseExtension

noncomputable section

open scoped InnerProductSpace
open Filter MeasureTheory
open scoped Topology

namespace ScalarPlusNuclear.Proofs

private theorem euclidean_inner_eq_zero_iff {n : ℕ} (hn : 0 < n) (x y : Hilb ℝ n) :
    ⟪x, y⟫_ℝ = 0 ↔ meanPair x.ofLp y.ofLp = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    meanPair, div_eq_zero_iff, hn', or_false, mul_comm]

theorem euclideanBlock_V_orthogonal {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) : (euclideanSubmodule b.V)ᗮ = euclideanSubmodule b.R := by
  ext x
  rw [Submodule.mem_orthogonal, mem_euclideanSubmodule]
  constructor
  · intro hx
    apply block_mem_R_of_orthogonal_V b hb x.ofLp
    intro v hv
    let y : Hilb ℝ b.N := WithLp.toLp 2 v
    exact (euclidean_inner_eq_zero_iff b.positive y x).mp
      (hx y ((mem_euclideanSubmodule b.V y).mpr hv))
  · intro hx y hy
    exact (euclidean_inner_eq_zero_iff b.positive y x).mpr
      (block_orthogonal_V_R b hb ((mem_euclideanSubmodule b.V y).mp hy) hx)

theorem euclideanBlock_R_orthogonal {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) : (euclideanSubmodule b.R)ᗮ = euclideanSubmodule b.V := by
  rw [← euclideanBlock_V_orthogonal b hb, Submodule.orthogonal_orthogonal]

theorem euclideanBlock_Kashin {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : BlockInvariant κ b) : EuclideanKashin κ (euclideanSubmodule b.V) ∧
      EuclideanKashin κ (euclideanSubmodule b.S) ∧ EuclideanKashin κ (euclideanSubmodule b.R) :=
  ⟨fun x hx => hb.1.2.2.2.2.2 x.ofLp (Or.inl ((mem_euclideanSubmodule b.V x).mp hx)),
    fun x hx => hb.1.2.2.2.2.2 x.ofLp (Or.inr ((mem_euclideanSubmodule b.S x).mp hx)),
    fun x hx => hb.2 x.ofLp ((mem_euclideanSubmodule b.R x).mp hx)⟩

/-- The same deterministic constant gives both extension directions for the block recursion. -/
theorem uniform_block_extensions_of_deletionSparseLower {κ β δ γ : ℝ}
    (hκ : 0 < κ) (hβ : 0 < β) (hβ₁ : β < 1) (hκβ : Real.sqrt β ≤ κ / 2)
    (hδ : 0 < δ) (hγ : 0 < γ)
    (hsmall : Real.sqrt β * (2 / (κ * κ) + (2 / κ) * (2 / κ) * (2 / κ)) ≤ 1 / 8) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {d e : ℕ} (b : ACBlock d) (a : ACBlock e),
      BlockInvariant κ b → BlockInvariant κ a →
      DeletionSparseLower (euclideanSubmodule b.S) (euclideanSubmodule a.V) β δ γ →
      DeletionSparseLower (euclideanSubmodule b.V) (euclideanSubmodule a.R) β δ γ →
      ACBlock.extension b.S a.R M ∧ ACBlock.extension b.V a.V M := by
  obtain ⟨M, hM, h⟩ := uniform_acBlock_extension_of_deletionSparseLower
    hκ hκ hβ hβ₁ hκβ hκβ hδ hγ hsmall
  refine ⟨M, hM, ?_⟩
  intro d e b a hb ha hSR hVV
  obtain ⟨hbV, hbS, _⟩ := euclideanBlock_Kashin b hb
  obtain ⟨haV, _, haR⟩ := euclideanBlock_Kashin a ha
  rw [← euclideanBlock_R_orthogonal a ha.1] at haV hSR
  rw [← euclideanBlock_V_orthogonal a ha.1] at haR hVV
  exact ⟨h b.N a.N b.positive a.positive b.S a.R hbS haV hSR,
    h b.N a.N b.positive a.positive b.V a.V hbV haR hVV⟩

/-- The extension conditions hold on a sample satisfying the block properties
and the sparse estimates for each earlier block. -/
theorem exists_block_of_sparse_failure_probabilities {κ M β δ γ : ℝ} {past : List ℕ}
    (hExt : ∀ {d e : ℕ} (b : ACBlock d) (a : ACBlock e),
      BlockInvariant κ b → BlockInvariant κ a →
      DeletionSparseLower (euclideanSubmodule b.S) (euclideanSubmodule a.V) β δ γ →
      DeletionSparseLower (euclideanSubmodule b.V) (euclideanSubmodule a.R) β δ γ →
      ACBlock.extension b.S a.R M ∧ ACBlock.extension b.V a.V M)
    (previous : ∀ i : Fin past.length, ACBlock past[i.val])
    (hPrevious : ∀ i, BlockInvariant κ (previous i)) {d : ℕ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (block : ∀ n, Ω n → ACBlock d)
    (hK : Tendsto (fun n => μ n {ω | ¬ BlockInvariant κ (block n ω)}) atTop (𝓝 0))
    (hR : Tendsto (fun n => μ n {ω | ¬ RowError (block n ω) past.length}) atTop (𝓝 0))
    (hSR : ∀ i, Tendsto (fun n => μ n {ω | ¬ DeletionSparseLower
      (euclideanSubmodule (block n ω).S) (euclideanSubmodule (previous i).V) β δ γ}) atTop (𝓝 0))
    (hVV : ∀ i, Tendsto (fun n => μ n {ω | ¬ DeletionSparseLower
      (euclideanSubmodule (block n ω).V) (euclideanSubmodule (previous i).R) β δ γ}) atTop (𝓝 0)) :
    ∃ b : ACBlock d, BlockInvariant κ b ∧
      (∀ i, ACBlock.extension b.S (previous i).R M ∧
        ACBlock.extension b.V (previous i).V M) ∧ RowError b past.length := by
  let good (n : ℕ) (i : (Fin past.length ⊕ Fin past.length) ⊕ Bool) (ω : Ω n) : Prop :=
    match i with
    | .inl (.inl j) => DeletionSparseLower
        (euclideanSubmodule (block n ω).S) (euclideanSubmodule (previous j).V) β δ γ
    | .inl (.inr j) => DeletionSparseLower
        (euclideanSubmodule (block n ω).V) (euclideanSubmodule (previous j).R) β δ γ
    | .inr false => BlockInvariant κ (block n ω)
    | .inr true => RowError (block n ω) past.length
  have hGood (i : (Fin past.length ⊕ Fin past.length) ⊕ Bool) :
      Tendsto (fun n => μ n {ω | ¬ good n i ω}) atTop (𝓝 0) := by
    rcases i with (i | i) | (_ | _)
    · exact hSR i
    · exact hVV i
    · exact hK
    · exact hR
  obtain ⟨n, ω, hω⟩ := (eventually_exists_of_finite_failures μ good hGood).exists
  refine ⟨block n ω, hω (.inr false), ?_, hω (.inr true)⟩
  intro i
  exact hExt _ _ (hω (.inr false)) (hPrevious i) (hω (.inl (.inl i))) (hω (.inl (.inr i)))

end ScalarPlusNuclear.Proofs
