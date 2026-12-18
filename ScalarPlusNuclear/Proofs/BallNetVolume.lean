import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped NNReal ENNReal

namespace ScalarPlusNuclear.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A subset of the unit ball has an internal net with the volume bound for that ball. -/
theorem exists_finite_ball_net (A : Set E) (hA : A ⊆ closedBall (0 : E) 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset E, (↑s : Set E) ⊆ A ∧
      (∀ x ∈ A, ∃ y ∈ s, dist x y ≤ r) ∧
      (s.card : ℝ) ≤ (1 + 2 / r) ^ Module.finrank ℝ E := by
  classical
  let : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  let δ : ℝ≥0 := ε / 2
  have hε : 0 < ε := hr
  have hδ : δ ≠ 0 := (div_pos hε (by norm_num : (0 : ℝ≥0) < 2)).ne'
  obtain ⟨N, _, hN, hcover⟩ := exists_finite_isCover_of_totallyBounded hδ
    ((isCompact_closedBall (0 : E) 1).totallyBounded.subset hA)
  have htwo : 2 * δ = ε := by
    dsimp [δ]
    ring
  have hpacking : packingNumber ε A ≠ ⊤ := by
    have hle := packingNumber_two_mul_le_externalCoveringNumber δ A
    rw [htwo] at hle
    exact ((hle.trans hcover.externalCoveringNumber_le_encard).trans_lt hN.encard_lt_top).ne
  let S := maximalSeparatedSet ε A
  have hS : S.Finite := by
    apply Set.encard_ne_top_iff.mp
    change (maximalSeparatedSet ε A).encard ≠ ⊤
    rwa [encard_maximalSeparatedSet hpacking]
  let s := hS.toFinset
  have hs : (↑s : Set E) = S := hS.coe_toFinset
  have hsub : (↑s : Set E) ⊆ A := hs ▸ maximalSeparatedSet_subset
  refine ⟨s, hsub, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp ((isCover_maximalSeparatedSet hpacking).subset_iUnion_closedBall hx)
    have hy' : y ∈ (↑s : Set E) := hs.symm ▸ hy
    exact ⟨y, hy', mem_closedBall.mp hxy⟩
  · let q : ℝ := r / 2
    have hq : 0 < q := half_pos hr
    have hsep : IsSeparated (↑ε) (↑s : Set E) := hs ▸ isSeparated_maximalSeparatedSet
    have hdisj : (↑s : Set E).PairwiseDisjoint (fun y => closedBall y q) := by
      intro x hx y hy hxy
      apply closedBall_disjoint_closedBall
      have ht : (ε : ℝ≥0∞) < edist x y := hsep hx hy hxy
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at ht
      have ht' : r < dist x y := (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy)).mp ht
      dsimp [q]
      linarith
    have hball : (⋃ y ∈ s, closedBall y q) ⊆ closedBall (0 : E) (1 + q) := by
      intro z hz
      obtain ⟨y, hy, hz⟩ := mem_iUnion₂.mp hz
      have hy' : dist y 0 ≤ (1 : ℝ) := hA (hsub hy)
      exact closedBall_subset_closedBall' (by linarith : q + dist y 0 ≤ 1 + q) hz
    let : MeasurableSpace E := borel E
    let : BorelSpace E := ⟨rfl⟩
    let μ : Measure E := (Module.finBasis ℝ E).addHaar
    let : IsAddHaarMeasure μ := isAddHaarMeasure_basis_addHaar _
    let M := μ.real (ball (0 : E) 1)
    have hM : 0 < M := ENNReal.toReal_pos (measure_ball_pos μ (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne
    let m := Module.finrank ℝ E
    have hvol : (s.card : ℝ) * (q ^ m * M) ≤ (1 + q) ^ m * M := by
      have hb := measureReal_mono (μ := μ) hball measure_closedBall_lt_top.ne
      rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_closedBall)
        (fun _ _ => measure_closedBall_lt_top.ne),
        μ.addHaar_real_closedBall (0 : E) (show 0 ≤ 1 + q by positivity)] at hb
      simpa only [μ.addHaar_real_closedBall _ hq.le, Finset.sum_const, nsmul_eq_mul] using hb
    have hvol' : (s.card : ℝ) * q ^ m ≤ (1 + q) ^ m :=
      le_of_mul_le_mul_right (by simpa only [mul_assoc] using hvol) hM
    calc
      (s.card : ℝ) ≤ (1 + q) ^ m / q ^ m := (le_div_iff₀ (pow_pos hq _)).mpr hvol'
      _ = ((1 + q) / q) ^ m := (div_pow _ _ _).symm
      _ = (1 + 2 / r) ^ Module.finrank ℝ E := by
        congr 1
        dsimp [q]
        field_simp
        ring

end ScalarPlusNuclear.Proofs
