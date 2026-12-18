import ScalarPlusNuclear.Proofs.GaussianRademacher
import ScalarPlusNuclear.Proofs.GaussianMiddleKashin

noncomputable section

open MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem gaussianColumnMap_norm {d : ℕ} (x : Fin d → X) :
    ‖gaussianColumnMap x‖ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
  refine (gaussianColumnMap x).opNorm_le_bound (Real.sqrt_nonneg _) fun g => ?_
  rw [gaussianColumnMap_apply]
  calc
    _ ≤ ∑ i, ‖x i‖ * |g i| := by
      simpa only [norm_smul, Real.norm_eq_abs, mul_comm] using
        norm_sum_le Finset.univ (fun i => g i • x i)
    _ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, |g i| ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs]

private theorem integrable_rademacher_gaussian {d : ℕ} (x : Fin d → X) :
    Integrable (fun g : Hilb ℝ d => rademacherMean (fun i => g i • x i))
      (stdGaussian (Hilb ℝ d)) := by
  simp_rw [rademacherMean_eq_sign_average]
  apply Integrable.div_const
  apply integrable_finsetSum
  intro e _
  let y (i : Fin d) := (if e i then (1 : ℝ) else -1) • x i
  have hnorm (g : Hilb ℝ d) :
      ‖∑ i, (if e i then (1 : ℝ) else -1) • g i • x i‖ = ‖gaussianColumnMap y g‖ := by
    simp only [gaussianColumnMap_apply, y, smul_smul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (g i)]
  simp_rw [hnorm]
  exact ((gaussianColumnMap y).integrable_comp IsGaussian.integrable_id).norm

/-- The Rademacher cotype bound gives Gaussian cotype with a uniform constant. -/
theorem gaussianCotype_of_rademacher (h : HasCotypeTwo ℝ X) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (x : Fin d → X),
      Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ C * gaussianMean x := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C / gaussianAbsoluteMoment, div_pos hC gaussianAbsoluteMoment_pos, ?_⟩
  intro d x
  let μ := stdGaussian (Hilb ℝ d)
  let s := Real.sqrt (∑ i, ‖x i‖ ^ 2)
  by_cases hz : s = 0
  · change s ≤ _
    rw [hz]
    exact mul_nonneg (div_nonneg hC.le gaussianAbsoluteMoment_pos.le) (integral_nonneg fun _ => norm_nonneg _)
  have hs : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (fun he => hz he.symm)
  let weight (i : Fin d) := ‖x i‖ / s
  have hw : Real.sqrt (∑ i, weight i ^ 2) = 1 := by
    simp only [weight, div_pow, ← Finset.sum_div]
    have hn : s ^ 2 = ∑ i, ‖x i‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [← hn, div_self (pow_ne_zero _ hz), Real.sqrt_one]
  let f (g : Hilb ℝ d) := ∑ i, weight i * (|g i| * ‖x i‖)
  have hf (g : Hilb ℝ d) : f g ≤ C * rademacherMean (fun i => g i • x i) := by
    calc
      _ ≤ Real.sqrt (∑ i, weight i ^ 2) * Real.sqrt (∑ i, (|g i| * ‖x i‖) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ _ := by
        rw [hw, one_mul, rademacherMean_eq_sign_average]
        simpa only [norm_smul, Real.norm_eq_abs] using hc d (fun i => g i • x i)
  have hi (i : Fin d) : Integrable (fun g : Hilb ℝ d => |g i|) μ := by
    simp_rw [← Real.norm_eq_abs]
    exact ((EuclideanSpace.proj i : Hilb ℝ d →L[ℝ] ℝ).integrable_comp
      (IsGaussian.integrable_id (μ := μ))).norm
  have hfi : Integrable f μ := integrable_finsetSum _ fun i _ =>
    ((hi i).mul_const ‖x i‖).const_mul (weight i)
  have hx (i : Fin d) : (∫ g : Hilb ℝ d, |g i| ∂μ) = gaussianAbsoluteMoment := by
    rw [← integral_map (by fun_prop : AEMeasurable (fun g : Hilb ℝ d => g i) μ)
      (by fun_prop : AEStronglyMeasurable (fun z : ℝ => |z|) (μ.map (fun g => g i))),
      stdGaussian_coordinate_map]
    rfl
  have hsum : (∑ i, weight i * ‖x i‖) = s := by
    simp only [weight, div_mul_eq_mul_div, ← Finset.sum_div, ← sq]
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖x i‖)]
    change s ^ 2 / s = s
    field_simp
  have hEq : (∫ g, f g ∂μ) = gaussianAbsoluteMoment * s := by
    rw [integral_finsetSum Finset.univ (fun i _ => ((hi i).mul_const ‖x i‖).const_mul (weight i))]
    simp only [integral_const_mul, integral_mul_const, hx]
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hle := integral_mono hfi ((integrable_rademacher_gaussian x).const_mul C) hf
  rw [hEq, integral_const_mul, ← gaussianMean_eq_integral_rademacherMean] at hle
  change s ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ gaussianAbsoluteMoment_pos, mul_comm]
  exact hle

end ScalarPlusNuclear.Proofs
