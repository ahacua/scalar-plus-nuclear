import ScalarPlusNuclear.Proofs.WishartBlockAlignment
import ScalarPlusNuclear.Proofs.GaussianWishartMoments
import ScalarPlusNuclear.Proofs.GaussianColumnInvariance
import ScalarPlusNuclear.Proofs.GaussianSupportPositivePart

noncomputable section

open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Matrix InnerProductSpace

namespace ScalarPlusNuclear.Proofs

theorem norm_frobeniusEncode_frameConjugate {n : ℕ} (u : OrthogonalFrame n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖frobeniusEncode (frameConjugate u A)‖ = ‖frobeniusEncode A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_frobeniusEncode_eq_trace, inner_frobeniusEncode_eq_trace]
  have hunit : star u.val * u.val = 1 := (Unitary.mem_iff.mp u.property).1
  have h : (frameConjugate u A)ᵀ * frameConjugate u A = frameConjugate u (Aᵀ * A) := by
    rw [frameConjugate, Matrix.transpose_mul, Matrix.transpose_mul]
    change (u.val * (Aᵀ * star u.val)) * (u.val * A * star u.val) =
      u.val * (Aᵀ * A) * star u.val
    calc
      _ = u.val * Aᵀ * (star u.val * u.val) * A * star u.val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hunit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h, trace_frameConjugate]

private def frobeniusEncodeLinear {n m : ℕ} :
    Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] EuclideanMatrix n m where
  toFun := frobeniusEncode
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def frobeniusTrace (n : ℕ) : EuclideanMatrix n n →L[ℝ] ℝ :=
  ∑ i : Fin n, EuclideanSpace.proj (i,i)

private theorem frobeniusTrace_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusTrace n (frobeniusEncode A) = A.trace := by
  simp [frobeniusTrace, frobeniusEncode, Matrix.trace, Matrix.diag_apply]

private theorem frobeniusDecode_matrixRotateColumns {n k : ℕ} (u : OrthogonalFrame n)
    (G : EuclideanMatrix n k) :
    frobeniusDecode (matrixRotateColumns (orthogonalFrameAction u) G) =
      u.val * frobeniusDecode G := by
  ext i j
  change euclideanColumn (matrixRotateColumns (orthogonalFrameAction u) G) j i = _
  rw [euclideanColumn_matrixRotateColumns]
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) u.val
    (WithLp.toLp 2 (fun l => G (l,j)))) i = _
  rw [Matrix.toEuclideanCLM_toLp]
  rfl

private theorem integrable_haar_conjugate_observable {n : ℕ} {Ω : Type*}
    [TopologicalSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hT : Continuous T) (hi : Integrable (fun x => frobeniusEncode (T x)) μ)
    (C : Matrix (Fin n) (Fin n) ℝ) {Ψ : EuclideanMatrix n n → ℝ} {L B : ℝ}
    (hΨ : Continuous Ψ) (hL : 0 ≤ L) (hGrowth : ∀ z, ‖Ψ z‖ ≤ L * ‖z‖ + B) :
    Integrable (fun p : OrthogonalFrame n × Ω =>
      Ψ (frobeniusEncode (frameConjugate p.1 (T p.2) - C))) ((orthogonalHaar n).prod μ) := by
  have hc : Continuous (fun p : OrthogonalFrame n × Ω =>
      Ψ (frobeniusEncode (frameConjugate p.1 (T p.2) - C))) :=
    hΨ.comp (continuous_frobeniusEncode.comp
      ((continuous_frameConjugate.comp (continuous_fst.prodMk (hT.comp continuous_snd))).sub
        continuous_const))
  have hmajor : Integrable (fun p : OrthogonalFrame n × Ω =>
      L * (‖frobeniusEncode (T p.2)‖ + ‖frobeniusEncode C‖) + B)
      ((orthogonalHaar n).prod μ) :=
    (((hi.norm.comp_snd _).add (integrable_const _)).const_mul _).add (integrable_const _)
  refine hmajor.mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  let x := frobeniusEncode (frameConjugate p.1 (T p.2) - C)
  have hx : ‖x‖ ≤ ‖frobeniusEncode (T p.2)‖ + ‖frobeniusEncode C‖ := by
    change ‖frobeniusEncode (frameConjugate p.1 (T p.2) - C)‖ ≤ _
    rw [frobeniusEncode_sub]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_frobeniusEncode_frameConjugate])
  calc
    ‖Ψ x‖ ≤ L * ‖x‖ + B := hGrowth x
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hx hL) _

/-- A convex test of a scaled Haar projection is bounded by the same
test of the Gaussian Gram matrix. Both tests use the same matrix subtraction. -/
theorem integral_haarProjection_le_gaussianWishart {k r n : ℕ} (hk : 0 < k)
    (e : Fin k ⊕ Fin r ≃ Fin n) (C : Matrix (Fin n) (Fin n) ℝ)
    {Ψ : EuclideanMatrix n n → ℝ} {L B : ℝ}
    (hΨ : ConvexOn ℝ univ Ψ) (hcΨ : Continuous Ψ) (hL : 0 ≤ L)
    (hGrowth : ∀ z, ‖Ψ z‖ ≤ L * ‖z‖ + B) :
    (∫ u, Ψ (frobeniusEncode ((n : ℝ) • frameConjugate u (matrixPadLeft e 1) - C))
      ∂orthogonalHaar n) ≤
      ∫ G : EuclideanMatrix n k, Ψ (gaussianWishart G - frobeniusEncode C)
        ∂stdGaussian (EuclideanMatrix n k) := by
  let μ := stdGaussian (EuclideanMatrix n k)
  let W (G : EuclideanMatrix n k) := frobeniusDecode (gaussianWishart G)
  let P : Matrix (Fin n) (Fin n) ℝ := matrixPadLeft e 1
  let T (G : EuclideanMatrix n k) := ((W G).trace / (k : ℝ)) • P
  let Φ (B : Matrix (Fin n) (Fin n) ℝ) := Ψ (frobeniusEncode B)
  have hΦ : ConvexOn ℝ univ Φ := by
    change ConvexOn ℝ univ (Ψ ∘ (frobeniusEncodeLinear (n := n) (m := n)))
    simpa using hΨ.comp_linearMap (frobeniusEncodeLinear (n := n) (m := n))
  have hΦc : Continuous Φ := hcΨ.comp continuous_frobeniusEncode
  have hWc : Continuous W := continuous_frobeniusDecode.comp continuous_gaussianWishart
  have hWi : Integrable (fun G => frobeniusEncode (W G)) μ := by
    simpa [W] using (integrable_gaussianWishart (n := n) (k := k))
  have hTr (G : EuclideanMatrix n k) : (W G).trace = frobeniusTrace n (gaussianWishart G) := by
    change (frobeniusDecode (gaussianWishart G)).trace = _
    rw [← frobeniusTrace_apply, frobeniusEncode_decode]
  have hTrace : Integrable (fun G => (W G).trace) μ := by
    simp_rw [hTr]
    exact (frobeniusTrace n).integrable_comp integrable_gaussianWishart
  have hMean : (∫ G, (W G).trace ∂μ) = (n : ℝ) * (k : ℝ) := by
    simp_rw [hTr]
    rw [(frobeniusTrace n).integral_comp_comm integrable_gaussianWishart, integral_gaussianWishart,
      frobeniusTrace_apply]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, mul_comm]
  have hTc : Continuous T := by
    change Continuous (fun G => ((W G).trace / (k : ℝ)) • P)
    simp_rw [hTr]
    exact (((frobeniusTrace n).continuous.comp continuous_gaussianWishart).div_const _).smul
      continuous_const
  have hTi : Integrable (fun G => frobeniusEncode (T G)) μ := by
    change Integrable (fun G => ((W G).trace / (k : ℝ)) • frobeniusEncode P) μ
    exact (hTrace.div_const _).smul_const _
  have hblock : ∀ᵐ G ∂μ, ∃ u : OrthogonalFrame n, ∃ A : Matrix (Fin k) (Fin k) ℝ,
      W G = frameConjugate u (matrixPadLeft e A) := ae_of_all _ fun G => by
    simpa [W, gaussianWishart] using
      exists_frameConjugate_matrixPadLeft_gram e (frobeniusDecode G)
  have h := integral_frameConjugate_expected_trace_le e μ W C hΦ hΦc hTrace hblock
    (integrable_haar_conjugate_observable hTc hTi C hcΨ hL hGrowth)
    (integrable_haar_conjugate_observable hWc hWi C hcΨ hL hGrowth)
  have hfactor : (n : ℝ) * (k : ℝ) / (k : ℝ) = n := by
    field_simp [show (k : ℝ) ≠ 0 by positivity]
  rw [hMean, hfactor] at h
  simp_rw [frameConjugate_smul] at h
  refine h.trans_eq ?_
  have hfixed (u : OrthogonalFrame n) :
      (∫ G, Φ (frameConjugate u (W G) - C) ∂μ) =
        ∫ G, Ψ (gaussianWishart G - frobeniusEncode C) ∂μ := by
    let S := matrixRotateColumns (m := k) (orthogonalFrameAction u)
    let f (G : EuclideanMatrix n k) := Ψ (gaussianWishart G - frobeniusEncode C)
    have hf : Continuous f := hcΨ.comp (continuous_gaussianWishart.sub continuous_const)
    have hrotate (G : EuclideanMatrix n k) : W (S G) = frameConjugate u (W G) := by
      simp only [W, gaussianWishart, frobeniusDecode_encode, S, frobeniusDecode_matrixRotateColumns,
        Matrix.transpose_mul]
      change (u.val * frobeniusDecode G) * ((frobeniusDecode G)ᵀ * star u.val) =
        u.val * (frobeniusDecode G * (frobeniusDecode G)ᵀ) * star u.val
      simp only [Matrix.mul_assoc]
    calc
      _ = ∫ G, f (S G) ∂μ := by
        congr 1
        ext G
        simp only [f, Φ, ← hrotate, frobeniusEncode_sub, W, frobeniusEncode_decode]
      _ = _ := by
        rw [← integral_map S.continuous.measurable.aemeasurable hf.aestronglyMeasurable,
          stdGaussian_map_matrixRotateColumns]
  simp [hfixed, μ]

theorem integral_haarProjection_finiteSupportPositivePart_le_gaussianWishart
    {ι : Type} [Fintype ι] {k r n : ℕ} (hk : 0 < k)
    (e : Fin k ⊕ Fin r ≃ Fin n) (C : Matrix (Fin n) (Fin n) ℝ)
    (A : ι → EuclideanMatrix n n) (a : ℝ) :
    (∫ u, finiteSupportPositivePart A a
      (frobeniusEncode ((n : ℝ) • frameConjugate u (matrixPadLeft e 1) - C)) ∂orthogonalHaar n) ≤
      ∫ G : EuclideanMatrix n k, finiteSupportPositivePart A a (gaussianWishart G - frobeniusEncode C)
        ∂stdGaussian (EuclideanMatrix n k) := by
  refine integral_haarProjection_le_gaussianWishart hk e C (convexOn_finiteSupportPositivePart A a)
    (continuous_finiteSupportPositivePart A a) (L := ∑ i, ‖A i‖) (B := |a|) (by positivity) ?_
  intro z
  rw [Real.norm_of_nonneg (finiteSupportPositivePart_nonneg A a z)]
  exact finiteSupportPositivePart_le_norm A a z

end ScalarPlusNuclear.Proofs
