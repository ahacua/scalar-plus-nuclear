import ScalarPlusNuclear.Proofs.GaussianDirectSumComparison
import Mathlib.Analysis.Convex.Integral

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def shiftedTest (A : ι → E) (a : ℝ) (z : E) : Option ι → ℝ
  | none => 0
  | some i => ⟪A i, z⟫_ℝ - a

/-- The positive part of a finite maximum of linear tests shifted by a
common threshold. The zero test handles an empty family. -/
def finiteSupportPositivePart (A : ι → E) (a : ℝ) (z : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (shiftedTest A a z)

theorem finiteSupportPositivePart_nonneg (A : ι → E) (a : ℝ) (z : E) :
    0 ≤ finiteSupportPositivePart A a z :=
  Finset.le_sup' (shiftedTest A a z) (Finset.mem_univ none)

theorem inner_sub_le_finiteSupportPositivePart (A : ι → E) (a : ℝ) (z : E) (i : ι) :
    ⟪A i, z⟫_ℝ - a ≤ finiteSupportPositivePart A a z :=
  Finset.le_sup' (shiftedTest A a z) (Finset.mem_univ (some i))

theorem finiteSupportPositivePart_le (A : ι → E) (a : ℝ) (z : E) {b : ℝ}
    (hb : 0 ≤ b) (hA : ∀ i, ⟪A i, z⟫_ℝ - a ≤ b) :
    finiteSupportPositivePart A a z ≤ b := by
  apply Finset.sup'_le
  rintro (_ | i) _
  · exact hb
  · exact hA i

theorem continuous_finiteSupportPositivePart (A : ι → E) (a : ℝ) :
    Continuous (finiteSupportPositivePart A a) := by
  refine Continuous.finset_sup'_apply Finset.univ_nonempty ?_
  rintro (_ | i) _
  · exact continuous_const
  · exact (continuous_const.inner continuous_id).sub continuous_const

theorem convexOn_finiteSupportPositivePart (A : ι → E) (a : ℝ) :
    ConvexOn ℝ Set.univ (finiteSupportPositivePart A a) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht hst
  apply finiteSupportPositivePart_le
  · exact add_nonneg (mul_nonneg hs (finiteSupportPositivePart_nonneg A a x))
      (mul_nonneg ht (finiteSupportPositivePart_nonneg A a y))
  · intro i
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
    calc
      _ = s * (⟪A i, x⟫_ℝ - a) + t * (⟪A i, y⟫_ℝ - a) := by
        linear_combination a * hst
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (inner_sub_le_finiteSupportPositivePart A a x i) hs)
        (mul_le_mul_of_nonneg_left (inner_sub_le_finiteSupportPositivePart A a y i) ht)

theorem finiteSupportPositivePart_le_norm (A : ι → E) (a : ℝ) (z : E) :
    finiteSupportPositivePart A a z ≤ (∑ i, ‖A i‖) * ‖z‖ + |a| := by
  apply finiteSupportPositivePart_le
  · positivity
  · intro i
    have hAi : ‖A i‖ ≤ ∑ j, ‖A j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (A j)) (Finset.mem_univ i)
    exact sub_le_iff_le_add.mpr (by
      have hnorm := (real_inner_le_norm (A i) z).trans
        (mul_le_mul_of_nonneg_right hAi (norm_nonneg z))
      linarith [neg_abs_le a])

theorem integrable_finiteSupportPositivePart [MeasurableSpace E] [BorelSpace E]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → E} (hX : Integrable X μ) (A : ι → E) (a : ℝ) :
    Integrable (fun ω => finiteSupportPositivePart A a (X ω)) μ := by
  refine ((hX.norm.const_mul (∑ i, ‖A i‖)).add (integrable_const |a|)).mono'
    ((continuous_finiteSupportPositivePart A a).comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (finiteSupportPositivePart_nonneg A a _)]
  exact finiteSupportPositivePart_le_norm A a (X ω)

theorem stdGaussian_integral_finiteSupportPositivePart_le
    {J K : Type} [Fintype J] [Fintype K] [Nonempty J]
    (u : ι → EuclideanSpace ℝ J) (v : ι → EuclideanSpace ℝ K) (a : ℝ)
    (hzero : ∀ i, ‖u i‖ ≤ ‖v i‖) (hinc : ∀ i j, ‖u i - u j‖ ≤ ‖v i - v j‖) :
    (∫ z, finiteSupportPositivePart u a z ∂stdGaussian (EuclideanSpace ℝ J)) ≤
      ∫ z, finiteSupportPositivePart v a z ∂stdGaussian (EuclideanSpace ℝ K) := by
  let u' (i : Option ι) := i.elim 0 u
  let v' (i : Option ι) := i.elim 0 v
  let m (i : Option ι) := i.elim 0 fun _ => -a
  have hdist (i j : Option ι) : ‖u' i - u' j‖ ≤ ‖v' i - v' j‖ := by
    cases i <;> cases j <;> simp [u', v', hzero, hinc]
  have hU (z : EuclideanSpace ℝ J) : (fun i => m i + ⟪u' i, z⟫_ℝ) = shiftedTest u a z := by
    funext i
    cases i <;> simp [m, u', shiftedTest, sub_eq_add_neg, add_comm]
  have hV (z : EuclideanSpace ℝ K) : (fun i => m i + ⟪v' i, z⟫_ℝ) = shiftedTest v a z := by
    funext i
    cases i <;> simp [m, v', shiftedTest, sub_eq_add_neg, add_comm]
  simpa only [hU, hV, finiteSupportPositivePart] using stdGaussian_integral_inner_maximum_le u' v' m hdist

end ScalarPlusNuclear.Proofs
