import ScalarPlusNuclear.Proofs.Blocks
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Topology.Instances.Matrix

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

private theorem gramSchmidt_formula {n d : ℕ} (f : Fin d → Hilb ℝ n) (i : Fin d) :
    gramSchmidt ℝ f i = f i - ∑ j ∈ Finset.Iio i,
      (⟪gramSchmidt ℝ f j, f i⟫_ℝ / ‖gramSchmidt ℝ f j‖ ^ 2) • gramSchmidt ℝ f j :=
  eq_sub_iff_add_eq.mpr (gramSchmidt_def'' ℝ f i).symm

theorem measurable_gramSchmidt_coord {n d : ℕ} (i : Fin d) :
    Measurable (fun f : Fin d → Hilb ℝ n => gramSchmidt ℝ f i) := by
  induction i using WellFounded.induction (wellFounded_lt (α := Fin d)) with
  | h i ih =>
    have heq : (fun f : Fin d → Hilb ℝ n => gramSchmidt ℝ f i) = fun f =>
        f i - ∑ j ∈ Finset.Iio i,
          (⟪gramSchmidt ℝ f j, f i⟫_ℝ / ‖gramSchmidt ℝ f j‖ ^ 2) • gramSchmidt ℝ f j :=
      funext fun f => gramSchmidt_formula f i
    rw [heq]
    refine (measurable_pi_apply i).sub (Finset.measurable_sum _ fun j hj => ?_)
    have h := ih j (Finset.mem_Iio.mp hj)
    exact ((h.inner (measurable_pi_apply i)).div (h.norm.pow_const 2)).smul h

theorem measurable_gramSchmidtNormed {n d : ℕ} :
    Measurable (fun f : Fin d → Hilb ℝ n => gramSchmidtNormed ℝ f) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact ((measurable_gramSchmidt_coord i).norm.inv).smul (measurable_gramSchmidt_coord i)

theorem gramSchmidt_comp_isometry {n d : ℕ} (U : Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n)
    (f : Fin d → Hilb ℝ n) (i : Fin d) :
    gramSchmidt ℝ (U ∘ f) i = U (gramSchmidt ℝ f i) := by
  induction i using WellFounded.induction (wellFounded_lt (α := Fin d)) with
  | h i ih =>
    rw [gramSchmidt_formula (U ∘ f) i, gramSchmidt_formula f i, map_sub, map_sum]
    apply congrArg (U (f i) - ·)
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ih j (Finset.mem_Iio.mp hj), Function.comp_apply, U.inner_map_map, U.norm_map, map_smul]

theorem gramSchmidtNormed_comp_isometry {n d : ℕ} (U : Hilb ℝ n ≃ₗᵢ[ℝ] Hilb ℝ n)
    (f : Fin d → Hilb ℝ n) : gramSchmidtNormed ℝ (U ∘ f) = U ∘ gramSchmidtNormed ℝ f := by
  funext i
  simp [gramSchmidtNormed, gramSchmidt_comp_isometry]

theorem measurableSet_independent_hilbert_family {n d : ℕ} :
    MeasurableSet {f : Fin d → Hilb ℝ n | LinearIndependent ℝ f} := by
  have h : Continuous (fun f : Fin d → Hilb ℝ n => (Matrix.gram ℝ f).det) := by
    apply Continuous.matrix_det
    apply continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.gram_apply]
    exact (continuous_apply i).inner (continuous_apply j)
  convert (isClosed_singleton.preimage h).isOpen_compl.measurableSet using 1
  ext f
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.symm

end ScalarPlusNuclear.Proofs
