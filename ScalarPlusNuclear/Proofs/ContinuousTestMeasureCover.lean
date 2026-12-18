import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

noncomputable section

open MeasureTheory Set TopologicalSpace

namespace ScalarPlusNuclear.Proofs

/-- For continuous tests on a second-countable parameter space, a bound
uniform over finite test families extends to all tests in a parameter set. -/
theorem measure_exists_gt_le_of_finite {X Ω : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace Ω]
    (μ : Measure Ω) (U : Set X) (f : Ω → X → ℝ) (c : ℝ) (b : ENNReal)
    (hc : ∀ ω, Continuous (f ω)) (hm : ∀ x, Measurable (fun ω => f ω x))
    (hfin : ∀ s : Finset X, (↑s : Set X) ⊆ U → μ {ω | ∃ x ∈ s, c < f ω x} ≤ b) :
    MeasurableSet {ω | ∃ x ∈ U, c < f ω x} ∧ μ {ω | ∃ x ∈ U, c < f ω x} ≤ b := by
  classical
  obtain ⟨D, hDcount, hDU, hUD⟩ := exists_countable_dense_subset U
  let : Countable D := hDcount.to_subtype
  let A (x : D) : Set Ω := {ω | c < f ω x.val}
  have hUnion : {ω | ∃ x ∈ U, c < f ω x} = ⋃ x : D, A x := by
    ext ω
    rw [mem_iUnion]
    constructor
    · rintro ⟨x, hx, hω⟩
      have hopen : IsOpen {y | c < f ω y} := isOpen_lt continuous_const (hc ω)
      obtain ⟨y, hy, hDy⟩ := mem_closure_iff.1 (hUD hx) _ hopen hω
      exact ⟨⟨y, hDy⟩, hy⟩
    · rintro ⟨x, hx⟩
      exact ⟨x.val, hDU x.property, hx⟩
  rw [hUnion]
  refine ⟨MeasurableSet.iUnion (fun x => measurableSet_lt measurable_const (hm x.val)), ?_⟩
  let S (s : Finset D) := ⋃ x ∈ s, A x
  have hS : Monotone S := fun s t hst => iUnion₂_mono' fun x hx => ⟨x, hst hx, le_rfl⟩
  have hUnionS : ⋃ s : Finset D, S s = ⋃ x : D, A x := by
    ext ω
    simp only [mem_iUnion, S]
    constructor
    · rintro ⟨s, x, _, hx⟩
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨{x}, x, Finset.mem_singleton_self _, hx⟩
  rw [← hUnionS, hS.measure_iUnion]
  apply iSup_le
  intro s
  let t := s.image Subtype.val
  have ht : (↑t : Set X) ⊆ U := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact hDU y.property
  have hSt : S s ⊆ {ω | ∃ x ∈ t, c < f ω x} := by
    intro ω hω
    obtain ⟨x, hx, hh⟩ := mem_iUnion₂.mp hω
    exact ⟨x.val, Finset.mem_image_of_mem _ hx, hh⟩
  exact (measure_mono hSt).trans (hfin t ht)

end ScalarPlusNuclear.Proofs
