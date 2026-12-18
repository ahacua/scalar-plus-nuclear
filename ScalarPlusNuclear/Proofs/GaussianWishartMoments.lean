import ScalarPlusNuclear.Proofs.WishartMatrixAlgebra
import ScalarPlusNuclear.Proofs.GaussianMatrixNormMean

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace ScalarPlusNuclear.Proofs

theorem norm_frobeniusDecode_eq_gaussianMatrixApply {n k : ℕ} (G : EuclideanMatrix n k) :
    ‖frobeniusDecode G‖ = ‖gaussianMatrixApply G‖ := by
  rw [Matrix.l2_opNorm_def]
  congr 1
  ext x i
  rw [gaussianMatrixApply_eq_rowDot, gaussianRowDotMap_apply]
  rfl

def gaussianWishart {n k : ℕ} (G : EuclideanMatrix n k) : EuclideanMatrix n n :=
  frobeniusEncode (frobeniusDecode G * (frobeniusDecode G)ᵀ)

theorem continuous_gaussianWishart {n k : ℕ} : Continuous (gaussianWishart (n := n) (k := k)) := by
  refine continuous_frobeniusEncode.comp (continuous_pi fun i => continuous_pi fun j => ?_)
  exact continuous_finsetSum Finset.univ fun l _ =>
    (EuclideanSpace.proj (i, l)).continuous.mul (EuclideanSpace.proj (j, l)).continuous

theorem integrable_gaussianWishart {n k : ℕ} :
    Integrable (gaussianWishart (n := n) (k := k)) (stdGaussian (EuclideanMatrix n k)) := by
  refine (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanMatrix n k))).norm.integrable_sq.mono'
    continuous_gaussianWishart.aestronglyMeasurable (ae_of_all _ fun G => ?_)
  calc
    _ ≤ ‖frobeniusDecode G‖ * ‖frobeniusEncode (frobeniusDecode G)ᵀ‖ :=
      frobeniusEncode_norm_mul_left_le _ _
    _ ≤ ‖G‖ ^ 2 := by
      rw [frobeniusEncode_norm_transpose, frobeniusEncode_decode, norm_frobeniusDecode_eq_gaussianMatrixApply,
        pow_two]
      exact mul_le_mul_of_nonneg_right (gaussianMatrixApply_norm_le_frobenius G) (norm_nonneg G)

private theorem integral_stdGaussian_coordinate_mul {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∫ g : EuclideanSpace ℝ ι, g i * g j ∂stdGaussian (EuclideanSpace ℝ ι)) = if i = j then 1 else 0 := by
  let μ := stdGaussian (EuclideanSpace ℝ ι)
  let b := EuclideanSpace.basisFun ι ℝ
  have hLp (i : ι) : MemLp (fun g : EuclideanSpace ℝ ι => g i) 2 μ :=
    IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by simp)
  have hmean (i : ι) : (∫ g : EuclideanSpace ℝ ι, g i ∂μ) = 0 :=
    integral_strongDual_stdGaussian (EuclideanSpace.proj i)
  have hc := covarianceBilin_apply_eq_cov (μ := μ) IsGaussian.memLp_two_id (b i) (b j)
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at hc
  simp only [b, EuclideanSpace.basisFun_inner] at hc
  rw [covariance_eq_sub (hLp i) (hLp j), hmean i, hmean j, mul_zero, sub_zero] at hc
  simp only [Pi.mul_apply] at hc
  rw [← hc]
  simpa only [b, EuclideanSpace.basisFun_inner] using (orthonormal_iff_ite.mp b.orthonormal) i j

theorem integral_gaussianWishart {n k : ℕ} :
    (∫ G : EuclideanMatrix n k, gaussianWishart G ∂stdGaussian (EuclideanMatrix n k)) =
      frobeniusEncode ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  ext ⟨i, j⟩
  have h := (EuclideanSpace.proj (i, j)).integral_comp_comm (integrable_gaussianWishart (n := n) (k := k))
  change (∫ G : EuclideanMatrix n k, ∑ l, G (i, l) * G (j, l) ∂stdGaussian _) =
    (∫ G : EuclideanMatrix n k, gaussianWishart G ∂stdGaussian _) (i, j) at h
  rw [← h, integral_finsetSum]
  · simp [frobeniusEncode, integral_stdGaussian_coordinate_mul, Matrix.smul_apply, Matrix.one_apply, mul_ite]
  · intro l _
    exact ((IsGaussian.memLp_dual (stdGaussian (EuclideanMatrix n k)) (EuclideanSpace.proj (i, l)) 2
      (by simp))).integrable_mul
        (IsGaussian.memLp_dual (stdGaussian (EuclideanMatrix n k)) (EuclideanSpace.proj (j, l)) 2 (by simp))

end ScalarPlusNuclear.Proofs
