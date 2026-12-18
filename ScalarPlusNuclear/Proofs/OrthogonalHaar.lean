import ScalarPlusNuclear.Proofs.Blocks
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

noncomputable section

open Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix

namespace ScalarPlusNuclear.Proofs

/-- Square orthogonal matrices in the topology of their entries. -/
abbrev OrthogonalFrame (n : ℕ) := unitary (Matrix (Fin n) (Fin n) ℝ)

private theorem orthogonalFrame_isCompact (n : ℕ) :
    IsCompact (↑(unitary (Matrix (Fin n) (Fin n) ℝ)) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  let C : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {O | ∀ i j, O i j ∈ Icc (-1 : ℝ) 1}
  have hC : IsCompact C := by
    exact isCompact_pi_infinite (s := fun _ : Fin n => {v : Fin n → ℝ | ∀ j, v j ∈ Icc (-1) 1})
      fun _ => isCompact_pi_infinite (s := fun _ : Fin n => Icc (-1 : ℝ) 1) fun _ => isCompact_Icc
  refine hC.of_isClosed_subset isClosed_unitary ?_
  intro O hO i j
  exact abs_le.mp (by
    simpa only [Real.norm_eq_abs] using entry_norm_bound_of_unitary hO i j)

instance orthogonalFrame_compactSpace (n : ℕ) : CompactSpace (OrthogonalFrame n) :=
  isCompact_iff_compactSpace.mp (orthogonalFrame_isCompact n)

instance orthogonalFrame_measurableSpace (n : ℕ) : MeasurableSpace (OrthogonalFrame n) :=
  borel _

instance orthogonalFrame_borelSpace (n : ℕ) : BorelSpace (OrthogonalFrame n) := ⟨rfl⟩

private def framePositiveCompact (n : ℕ) : PositiveCompacts (OrthogonalFrame n) :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- Haar probability measure of the full orthogonal frame. -/
def orthogonalHaar (n : ℕ) : Measure (OrthogonalFrame n) :=
  Measure.haarMeasure (framePositiveCompact n)

instance orthogonalHaar_probability (n : ℕ) : IsProbabilityMeasure (orthogonalHaar n) :=
  ⟨haarMeasure_self (K₀ := framePositiveCompact n)⟩

instance orthogonalHaar_haar (n : ℕ) : IsHaarMeasure (orthogonalHaar n) :=
  inferInstanceAs (IsHaarMeasure (Measure.haarMeasure (framePositiveCompact n)))

instance orthogonalHaar_rightInvariant (n : ℕ) : IsMulRightInvariant (orthogonalHaar n) := by
  constructor
  intro u
  let ν := (orthogonalHaar n).map (· * u)
  have : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]
    rw [Measure.map_apply (measurable_mul_const u) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsHaarMeasure ν := isHaarMeasure_map_mul_right (orthogonalHaar n) u
  exact isHaarMeasure_eq_of_isProbabilityMeasure ν (orthogonalHaar n)

theorem orthogonalHaar_mul_left {n : ℕ} (u : OrthogonalFrame n) :
    MeasurePreserving (u * ·) (orthogonalHaar n) (orthogonalHaar n) :=
  measurePreserving_mul_left _ u

theorem orthogonalHaar_mul_right {n : ℕ} (u : OrthogonalFrame n) :
    MeasurePreserving (· * u) (orthogonalHaar n) (orthogonalHaar n) :=
  measurePreserving_mul_right _ u

/-- The Euclidean action of an orthogonal matrix. -/
def orthogonalFrameAction {n : ℕ} : OrthogonalFrame n ≃* (Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n) :=
  let f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let f' : Matrix (Fin n) (Fin n) ℝ ≃⋆* (Hilb ℝ n →L[ℝ] Hilb ℝ n) :=
    { f.toMulEquiv with map_star' := map_star f }
  (Unitary.mapEquiv f').toMulEquiv.trans Unitary.linearIsometryEquiv

/-- The basis obtained by applying an orthogonal matrix to the coordinate basis. -/
def orthogonalFrameBasis {n : ℕ} (u : OrthogonalFrame n) : OrthonormalBasis (Fin n) ℝ (Hilb ℝ n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).map (orthogonalFrameAction u)

end ScalarPlusNuclear.Proofs
