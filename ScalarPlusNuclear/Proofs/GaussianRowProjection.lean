import ScalarPlusNuclear.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

noncomputable section

open MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

/-- Take the dot product of each row with the same Euclidean vector. -/
def gaussianRowDotMap {n m : ℕ} (u : Hilb ℝ m) :
    EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] Hilb ℝ n :=
  ∑ p : Fin n × Fin m, (EuclideanSpace.proj p).smulRight (u p.2 • unitVec ℝ p.1)

theorem gaussianRowDotMap_apply {n m : ℕ} (u : Hilb ℝ m)
    (A : EuclideanSpace ℝ (Fin n × Fin m)) (i : Fin n) :
    gaussianRowDotMap u A i = ∑ j : Fin m, A (i, j) * u j := by
  simp [gaussianRowDotMap, Fintype.sum_prod_type, unitVec, EuclideanSpace.single, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.single_apply, mul_ite]

private theorem gaussianRowDotMap_basis {n m : ℕ} (u : Hilb ℝ m) (p : Fin n × Fin m) :
    gaussianRowDotMap u (EuclideanSpace.basisFun (Fin n × Fin m) ℝ p) =
      u p.2 • unitVec ℝ p.1 := by
  simp [gaussianRowDotMap, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply,
    ite_smul]

/-- Applying a common unit-vector test in each row of an independent Gaussian
array produces a standard Gaussian vector of row dot products. -/
theorem stdGaussian_map_rowDot {n m : ℕ} (u : Hilb ℝ m) (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin n × Fin m))).map (gaussianRowDotMap u) =
      stdGaussian (Hilb ℝ n) := by
  apply Measure.ext_of_charFunDual
  funext f
  have hsq : ‖f.comp (gaussianRowDotMap u)‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [(EuclideanSpace.basisFun (Fin n × Fin m) ℝ).norm_dual (f.comp (gaussianRowDotMap u)),
      (EuclideanSpace.basisFun (Fin n) ℝ).norm_dual f]
    simp only [ContinuousLinearMap.comp_apply]
    simp_rw [gaussianRowDotMap_basis, map_smul, smul_eq_mul, mul_pow]
    rw [Fintype.sum_prod_type]
    have hu₂ : ∑ j, u j ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
    simp_rw [← Finset.sum_mul, hu₂, one_mul, EuclideanSpace.basisFun_apply, unitVec]
  have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian, hnorm]

end ScalarPlusNuclear.Proofs
