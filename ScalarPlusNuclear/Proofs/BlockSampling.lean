import ScalarPlusNuclear.Proofs.AdaptiveBlocks

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ScalarPlusNuclear.Proofs

/-- Finitely many properties whose failure probabilities tend to zero hold
simultaneously on some sample for every sufficiently large index. -/
theorem eventually_exists_of_finite_failures {ι : Type} [Fintype ι]
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (good : ∀ n, ι → Ω n → Prop)
    (hf : ∀ i, Tendsto (fun n => μ n {ω | ¬ good n i ω}) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ ω : Ω n, ∀ i, good n i ω := by
  classical
  have hsum : Tendsto (fun n => ∑ i, μ n {ω | ¬ good n i ω}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hf i)
  filter_upwards [(tendsto_order.mp hsum).2 1 zero_lt_one] with n hlt
  by_contra! h
  have heq : (⋃ i, {ω : Ω n | ¬ good n i ω}) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    obtain ⟨i, hi⟩ := h ω
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hle := measure_iUnion_fintype_le (μ n) (fun i => {ω | ¬ good n i ω})
  rw [heq, measure_univ] at hle
  exact (not_lt_of_ge hle) hlt

/-- Almost-sure eventual avoidance of measurable events implies that their
probabilities tend to zero. -/
theorem tendsto_measure_zero_of_ae_eventually_notMem {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (bad : ℕ → Set Ω)
    (hbad : ∀ n, MeasurableSet (bad n))
    (hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ bad n) :
    Tendsto (fun n => P (bad n)) atTop (𝓝 0) := by
  let tail (n : ℕ) := ⋃ k ≥ n, bad k
  have htail (n : ℕ) : MeasurableSet (tail n) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hbad k
  have hanti : Antitone tail := by
    intro n m hnm ω hω
    simp only [tail, Set.mem_iUnion, exists_prop] at hω ⊢
    obtain ⟨k, hk, h⟩ := hω
    exact ⟨k, hnm.trans hk, h⟩
  have hnull : P (⋂ n, tail n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hae] with ω hω
    obtain ⟨n, hn⟩ := eventually_atTop.1 hω
    intro h
    have h' := Set.mem_iInter.1 h n
    simp only [tail, Set.mem_iUnion, exists_prop] at h'
    obtain ⟨k, hk, hmem⟩ := h'
    exact hn k hk hmem
  have hlim := tendsto_measure_iInter_atTop (fun n => (htail n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top P _⟩
  rw [hnull] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun n => measure_mono
      (fun ω hω => Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨le_rfl, hω⟩⟩))

/-- The block conditions may be estimated individually under a common
sequence of sample measures. -/
theorem exists_block_of_failure_probabilities {κ M : ℝ} {past : List ℕ}
    (previous : ∀ i : Fin past.length, ACBlock past[i.val]) {d : ℕ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (block : ∀ n, Ω n → ACBlock d)
    (hK : Tendsto (fun n => μ n {ω | ¬ BlockInvariant κ (block n ω)}) atTop (𝓝 0))
    (hR : Tendsto (fun n => μ n {ω | ¬ RowError (block n ω) past.length}) atTop (𝓝 0))
    (hSR : ∀ i, Tendsto
      (fun n => μ n {ω | ¬ ACBlock.extension (block n ω).S (previous i).R M}) atTop (𝓝 0))
    (hVV : ∀ i, Tendsto
      (fun n => μ n {ω | ¬ ACBlock.extension (block n ω).V (previous i).V M}) atTop (𝓝 0)) :
    ∃ b : ACBlock d, BlockInvariant κ b ∧
      (∀ i, ACBlock.extension b.S (previous i).R M ∧
        ACBlock.extension b.V (previous i).V M) ∧ RowError b past.length := by
  let good (n : ℕ) (i : (Fin past.length ⊕ Fin past.length) ⊕ Bool) (ω : Ω n) : Prop :=
    match i with
    | .inl (.inl j) => ACBlock.extension (block n ω).S (previous j).R M
    | .inl (.inr j) => ACBlock.extension (block n ω).V (previous j).V M
    | .inr false => BlockInvariant κ (block n ω)
    | .inr true => RowError (block n ω) past.length
  have hG (i : (Fin past.length ⊕ Fin past.length) ⊕ Bool) :
      Tendsto (fun n => μ n {ω | ¬ good n i ω}) atTop (𝓝 0) := by
    rcases i with (i | i) | (_ | _)
    · exact hSR i
    · exact hVV i
    · exact hK
    · exact hR
  obtain ⟨n, ω, hω⟩ := (eventually_exists_of_finite_failures μ good hG).exists
  exact ⟨block n ω, hω (.inr false),
    fun i => ⟨hω (.inl (.inl i)), hω (.inl (.inr i))⟩, hω (.inr true)⟩

end ScalarPlusNuclear.Proofs
