import ScalarPlusNuclear.Proofs.GaussianInterpolation
import Mathlib.Probability.Distributions.Gaussian.Multivariate

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Gaussian comparison for two families on different Euclidean coordinate
spaces, with the same deterministic means. -/
theorem stdGaussian_integral_inner_maximum_le {J K : Type} [Fintype J] [Fintype K] [Nonempty J]
    (u : ι → EuclideanSpace ℝ J) (v : ι → EuclideanSpace ℝ K) (m : ι → ℝ)
    (hinc : ∀ i j, ‖u i - u j‖ ≤ ‖v i - v j‖) :
    (∫ z, Finset.univ.sup' Finset.univ_nonempty (fun i => m i + ⟪u i, z⟫_ℝ)
      ∂stdGaussian (EuclideanSpace ℝ J)) ≤
    ∫ z, Finset.univ.sup' Finset.univ_nonempty (fun i => m i + ⟪v i, z⟫_ℝ)
      ∂stdGaussian (EuclideanSpace ℝ K) := by
  let ν := gaussianReal 0 1
  let d := Fintype.card (J ⊕ K)
  let n := d - 1
  have hd : 0 < d := Fintype.card_pos
  let e : Fin (n + 1) ≃ J ⊕ K :=
    (finCongr (show n + 1 = d by omega)).trans (Fintype.equivFin _).symm
  let q := MeasurableEquiv.piCongrLeft (fun _ : J ⊕ K => ℝ) e
  let p := MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ K => ℝ)
  have hq : MeasurePreserving q (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) :=
    measurePreserving_piCongrLeft (fun _ => ν) e
  have hp : MeasurePreserving p (Measure.pi fun _ => ν)
      ((Measure.pi fun _ : J => ν).prod (Measure.pi fun _ : K => ν)) :=
    measurePreserving_sumPiEquivProdPi (fun _ => ν)
  have hq_apply (z : Fin (n + 1) → ℝ) (x : J ⊕ K) : q z x = z (e.symm x) := by
    simpa only [q, e.apply_symm_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e z (e.symm x)
  let U (i : ι) (l : Fin (n + 1)) := Sum.elim (u i).ofLp (fun _ => 0) (e l)
  let V (i : ι) (l : Fin (n + 1)) := Sum.elim (fun _ => 0) (v i).ofLp (e l)
  have horth (i j : ι) : ∑ l, U i l * V j l = 0 := by
    change ∑ l, (fun x => Sum.elim (u i).ofLp (fun _ => 0) x *
      Sum.elim (fun _ => 0) (v j).ofLp x) (e l) = 0
    rw [e.sum_comp (fun x => Sum.elim (u i).ofLp (fun _ => 0) x *
      Sum.elim (fun _ => 0) (v j).ofLp x)]
    simp [Fintype.sum_sum_type]
  have hinc' (i j : ι) : ∑ l, (U i l - U j l) ^ 2 ≤ ∑ l, (V i l - V j l) ^ 2 := by
    change (∑ l, (fun x => (Sum.elim (u i).ofLp (fun _ => 0) x -
      Sum.elim (u j).ofLp (fun _ => 0) x) ^ 2) (e l)) ≤
      ∑ l, (fun x => (Sum.elim (fun _ => 0) (v i).ofLp x -
        Sum.elim (fun _ => 0) (v j).ofLp x) ^ 2) (e l)
    rw [e.sum_comp (fun x => (Sum.elim (u i).ofLp (fun _ => 0) x -
        Sum.elim (u j).ofLp (fun _ => 0) x) ^ 2),
      e.sum_comp (fun x => (Sum.elim (fun _ => 0) (v i).ofLp x -
        Sum.elim (fun _ => 0) (v j).ofLp x) ^ 2)]
    simpa [Fintype.sum_sum_type, EuclideanSpace.real_norm_sq_eq] using
      (pow_le_pow_left₀ (norm_nonneg _) (hinc i j) 2)
  let FU (z : J → ℝ) := Finset.univ.sup' Finset.univ_nonempty
    (fun i => m i + ⟪u i, WithLp.toLp 2 z⟫_ℝ)
  let FV (z : K → ℝ) := Finset.univ.sup' Finset.univ_nonempty
    (fun i => m i + ⟪v i, WithLp.toLp 2 z⟫_ℝ)
  have heU (z : Fin (n + 1) → ℝ) : gaussianAffineFamily U m z =
      fun i => m i + ⟪u i, WithLp.toLp 2 (p (q z)).1⟫_ℝ := by
    funext i
    simp only [gaussianAffineFamily, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    congr 1
    change (∑ l, Sum.elim (u i).ofLp (fun _ => 0) (e l) * z l) =
      ∑ j, (q z (Sum.inl j)) * u i j
    simp only [hq_apply]
    calc
      _ = ∑ l, (fun x => Sum.elim (u i).ofLp (fun _ => 0) x * z (e.symm x)) (e l) := by simp
      _ = ∑ x, Sum.elim (u i).ofLp (fun _ => 0) x * z (e.symm x) :=
        e.sum_comp (fun x => Sum.elim (u i).ofLp (fun _ => 0) x * z (e.symm x))
      _ = _ := by simp [Fintype.sum_sum_type, mul_comm]
  have heV (z : Fin (n + 1) → ℝ) : gaussianAffineFamily V m z =
      fun i => m i + ⟪v i, WithLp.toLp 2 (p (q z)).2⟫_ℝ := by
    funext i
    simp only [gaussianAffineFamily, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    congr 1
    change (∑ l, Sum.elim (fun _ => 0) (v i).ofLp (e l) * z l) =
      ∑ j, (q z (Sum.inr j)) * v i j
    simp only [hq_apply]
    calc
      _ = ∑ l, (fun x => Sum.elim (fun _ => 0) (v i).ofLp x * z (e.symm x)) (e l) := by simp
      _ = ∑ x, Sum.elim (fun _ => 0) (v i).ofLp x * z (e.symm x) :=
        e.sum_comp (fun x => Sum.elim (fun _ => 0) (v i).ofLp x * z (e.symm x))
      _ = _ := by simp [Fintype.sum_sum_type, mul_comm]
  have hcomp := gaussianAffineFamily_integral_maximum_le U V m horth hinc'
  simp_rw [heU, heV] at hcomp
  change (∫ z, FU (p (q z)).1 ∂Measure.pi (fun _ => ν)) ≤
    ∫ z, FV (p (q z)).2 ∂Measure.pi (fun _ => ν) at hcomp
  rw [hq.integral_comp' (fun x => FU (p x).1), hq.integral_comp' (fun x => FV (p x).2),
    hp.integral_comp' (fun x => FU x.1), hp.integral_comp' (fun x => FV x.2),
    integral_fun_fst, integral_fun_snd] at hcomp
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hcomp
  rw [← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian, integral_map, integral_map]
  · exact hcomp
  all_goals
    first
    | exact (PiLp.continuous_toLp 2 _).measurable.aemeasurable
    | apply Continuous.aestronglyMeasurable
      exact Continuous.finset_sup'_apply Finset.univ_nonempty
        (fun i _ => continuous_const.add (continuous_const.inner continuous_id))

end ScalarPlusNuclear.Proofs
