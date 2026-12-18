import ScalarPlusNuclear.Proofs.GaussianRowProjection
import Mathlib.Probability.Independence.Basic

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ScalarPlusNuclear.Proofs

private theorem gaussianRowDotMap_basis' {n m : ℕ} (u : Hilb ℝ m) (p : Fin n × Fin m) :
    gaussianRowDotMap u (EuclideanSpace.basisFun (Fin n × Fin m) ℝ p) =
      u p.2 • unitVec ℝ p.1 := by
  simp [gaussianRowDotMap, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply,
    ite_smul]

private theorem stdGaussian_map_rowDot_eq_scale {n m : ℕ} (u : Hilb ℝ m) :
    (stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))).map (gaussianRowDotMap u) =
      (stdGaussian (Hilb ℝ n)).map (‖u‖ • ContinuousLinearMap.id ℝ (Hilb ℝ n)) := by
  apply Measure.ext_of_charFunDual
  funext f
  let T := ‖u‖ • ContinuousLinearMap.id ℝ (Hilb ℝ n)
  have hT : f.comp T = ‖u‖ • f := by ext x; simp [T]
  have hsq : ‖f.comp (gaussianRowDotMap u)‖ ^ 2 = ‖f.comp T‖ ^ 2 := by
    rw [hT, norm_smul, Real.norm_of_nonneg (norm_nonneg u), mul_pow,
      (EuclideanSpace.basisFun (Fin n × Fin m) ℝ).norm_dual (f.comp (gaussianRowDotMap u)),
      (EuclideanSpace.basisFun (Fin n) ℝ).norm_dual f]
    simp only [ContinuousLinearMap.comp_apply]
    simp_rw [gaussianRowDotMap_basis', map_smul, smul_eq_mul, mul_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, mul_comm (‖u‖ ^ 2),
      Finset.sum_mul, EuclideanSpace.basisFun_apply, unitVec]
  have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [charFunDual_map, charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian, hnorm]

/-- Dotting every row with the same vector gives a product Gaussian law, including
the degenerate case in which the vector is zero. -/
theorem stdGaussian_map_rowDot_pi {n m : ℕ} (u : Hilb ℝ m) :
    (stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))).map (fun A i => ∑ j : Fin m, A (i,j) * u j) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 (‖u‖₊ ^ 2)) := by
  let B := EuclideanSpace ℝ (Fin n × Fin m)
  let T : Hilb ℝ n →L[ℝ] Hilb ℝ n := ‖u‖ • ContinuousLinearMap.id ℝ (Hilb ℝ n)
  let f : Hilb ℝ n → (Fin n → ℝ) := WithLp.ofLp
  let g : (Fin n → ℝ) → Hilb ℝ n := WithLp.toLp 2
  let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hR : (fun A : B => fun i => ∑ j : Fin m, A (i,j) * u j) = f ∘ gaussianRowDotMap u := by
    funext A i
    exact (gaussianRowDotMap_apply u A i).symm
  rw [hR, ← Measure.map_map hf (gaussianRowDotMap u).continuous.measurable,
    stdGaussian_map_rowDot_eq_scale]
  change ((stdGaussian (Hilb ℝ n)).map T).map f = _
  rw [Measure.map_map hf T.continuous.measurable, ← show μ.map g = stdGaussian (Hilb ℝ n) from
    map_pi_eq_stdGaussian, Measure.map_map (hf.comp T.continuous.measurable) hg]
  change μ.map (fun x : Fin n → ℝ => fun i => ‖u‖ * x i) = _
  rw [Measure.pi_map_pi (fun i : Fin n => (by fun_prop : Measurable (fun x : ℝ => ‖u‖ * x)).aemeasurable)]
  have hv : NNReal.mk (‖u‖ ^ 2) (sq_nonneg _) = ‖u‖₊ ^ 2 := by
    apply Subtype.ext
    simp
  simp only [gaussianReal_map_const_mul, mul_zero, mul_one, hv]

theorem stdGaussian_rowDot_hasLaw {n m : ℕ} (u : Hilb ℝ m) (i : Fin n) :
    HasLaw (fun A : EuclideanSpace ℝ (Fin n × Fin m) => ∑ j : Fin m, A (i,j) * u j)
      (gaussianReal 0 (‖u‖₊ ^ 2)) (stdGaussian _) := by
  let R (A : EuclideanSpace ℝ (Fin n × Fin m)) (i : Fin n) := ∑ j : Fin m, A (i,j) * u j
  have hR : Measurable R := by dsimp [R]; fun_prop
  have hm (x : Fin n) : Measurable (fun A => R A x) := (measurable_pi_apply x).comp hR
  refine ⟨(hm i).aemeasurable, ?_⟩
  change (stdGaussian _).map ((fun v : Fin n → ℝ => v i) ∘ R) = _
  rw [← Measure.map_map (measurable_pi_apply i) hR, stdGaussian_map_rowDot_pi, Measure.pi_map_eval]
  simp

theorem stdGaussian_rowDot_iIndepFun {n m : ℕ} (u : Hilb ℝ m) :
    iIndepFun (fun (i : Fin n) (A : EuclideanSpace ℝ (Fin n × Fin m)) => ∑ j : Fin m, A (i,j) * u j)
      (stdGaussian _) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (stdGaussian_rowDot_hasLaw u i).aemeasurable)).2
  simp_rw [(stdGaussian_rowDot_hasLaw u _).map_eq]
  exact stdGaussian_map_rowDot_pi u

end ScalarPlusNuclear.Proofs
