import ScalarPlusNuclear.Proofs.GaussianHaarWishart
import ScalarPlusNuclear.Proofs.GaussianSparseComparator
import ScalarPlusNuclear.Proofs.WishartComparison
import ScalarPlusNuclear.Proofs.WishartExpectationBound
import ScalarPlusNuclear.Proofs.SparseProjectionHaarMatrix
import ScalarPlusNuclear.Proofs.FiniteSupportProbability
import ScalarPlusNuclear.Proofs.ProjectionMatrixContraction

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix InnerProductSpace Topology ENNReal

namespace ScalarPlusNuclear.Proofs

private def comparatorThreshold (σ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt σ * Real.sqrt (standardGaussianEvenMoment 2) * 2)

private def comparatorError (σ : ℝ) (m n : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt σ) * (m : ℝ) *
    Real.sqrt (Real.sqrt (Real.sqrt (standardGaussianEvenMoment 4 * (2 : ℝ) ^ 4 / n)))

private def projectionErrorBound (σ : ℝ) (m n : ℕ) : ℝ :=
  52 * comparatorError σ m n + 4 * comparatorThreshold σ * Real.sqrt n * (1 / 4 : ℝ) ^ n

private theorem integral_haarProjection_finiteFamily_le {ι : Type} [Fintype ι]
    {n k r m : ℕ} (hk : 0 < k) (e : Fin k ⊕ Fin r ≃ Fin n)
    (P D : Matrix (Fin m) (Fin m) ℝ) (hP : Pᵀ = P)
    (hPcontract : ∀ x : Fin m → ℝ, ∑ j, (P *ᵥ x) j ^ 2 ≤ ∑ j, x j ^ 2)
    (hD : ‖frobeniusEncode D‖ ^ 2 ≤ 2) {σ ξ : ℝ} (hσ : 0 ≤ σ)
    (hsmall : 48 * comparatorThreshold σ ≤ ξ / 2)
    (E : ι → Matrix (Fin n) (Fin m) ℝ) (hE : ∀ i, ‖frobeniusEncode (E i)‖ ≤ 1)
    (hsparse : ∀ i j, ((Finset.univ.filter (fun l => E i l j ≠ 0)).card : ℝ) ≤ σ * n)
    (hED : ∀ (i : ι) (x : Fin m → ℝ), ∑ j, (E i *ᵥ x) j ^ 2 ≤ ∑ j, (D *ᵥ x) j ^ 2) :
    let A (i : ι) := frobeniusEncode (E i * P * (E i)ᵀ)
    let a := (n : ℝ) * (ξ / 2)
    (∫ u, finiteSupportPositivePart A a (frobeniusEncode ((n : ℝ) •
      frameConjugate u (matrixPadLeft e 1) - (k : ℝ) • 1)) ∂orthogonalHaar n) / (n : ℝ) ≤
        projectionErrorBound σ m n := by
  intro A a
  have hnk : k ≤ n := by
    have hc := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  have hn := hk.trans_le hnk
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let s := ⌊σ * (n : ℝ)⌋₊
  have hs : (s : ℝ) / n ≤ σ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact Nat.floor_le (mul_nonneg hσ (Nat.cast_nonneg _))
  have hs' (i : ι) (j : Fin m) : (Finset.univ.filter (fun l => E i l j ≠ 0)).card ≤ s :=
    Nat.le_floor (hsparse i j)
  have hDP : ‖frobeniusEncode (D * P)‖ ^ 2 ≤ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (frobeniusEncode_mul_right_contraction D P hP hPcontract) 2).trans hD
  have hcompare (H : EuclideanMatrix n k) :
      (∫ G, finiteSupportPositivePart A a
        (frobeniusEncode (frobeniusDecode G * (frobeniusDecode H)ᵀ +
          frobeniusDecode H * (frobeniusDecode G)ᵀ)) ∂stdGaussian (EuclideanMatrix n k)) ≤
        4 * ‖gaussianMatrixApply H‖ * Real.sqrt n * comparatorError σ m n +
          max 0 (4 * ‖gaussianMatrixApply H‖ * Real.sqrt n * comparatorThreshold σ - a) := by
    let H₀ := frobeniusDecode H
    refine (integral_wishart_polarized_compare E P D hP hED H₀ a).trans ?_
    rw [norm_frobeniusDecode_eq_gaussianMatrixApply]
    exact integral_gaussianRightProduct_finiteSupportPositivePart_le hn (D * P) hs hDP E hE hs'
      (by positivity) a
  refine (div_le_div_of_nonneg_right
    (integral_haarProjection_finiteSupportPositivePart_le_gaussianWishart hk e
      ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) A a) (Nat.cast_nonneg n)).trans ?_
  apply gaussianWishart_finiteSupportPositivePart_div_le hn hnk A
    (hθ := by unfold comparatorThreshold; positivity) (hε := by unfold comparatorError; positivity)
    hsmall hcompare

private theorem orthogonalHaar_bad_centeredSparseProjectionGramBound_le
    {n k r m : ℕ} (hk : 0 < k) (e : Fin k ⊕ Fin r ≃ Fin n)
    (P D : Matrix (Fin m) (Fin m) ℝ) (hP : Pᵀ = P)
    (hPcontract : ∀ x : Fin m → ℝ, ∑ j, (P *ᵥ x) j ^ 2 ≤ ∑ j, x j ^ 2)
    (hD : ‖frobeniusEncode D‖ ^ 2 ≤ 2) {σ ξ : ℝ} (hσ : 0 ≤ σ) (hξ : 0 < ξ)
    (hsmall : 48 * comparatorThreshold σ ≤ ξ / 2) :
    orthogonalHaar n {u | ¬ CenteredSparseProjectionGramBound
        (frameConjugate u (matrixPadLeft e 1)) P D σ ((k : ℝ) / n) ξ} ≤
      ENNReal.ofReal (projectionErrorBound σ m n / (ξ / 2)) := by
  classical
  let : SecondCountableTopology (Matrix (Fin n) (Fin m) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin m → ℝ))
  let μ := orthogonalHaar n
  let α := (k : ℝ) / n
  let a := (n : ℝ) * (ξ / 2)
  let U (u : OrthogonalFrame n) := frameConjugate u (matrixPadLeft e 1)
  let Z (u : OrthogonalFrame n) := frobeniusEncode ((n : ℝ) • U u - (k : ℝ) • 1)
  let S : Set (Matrix (Fin n) (Fin m) ℝ) :=
    {E | ‖frobeniusEncode E‖ = 1 ∧
      (∀ j, ((Finset.univ.filter (fun l => E l j ≠ 0)).card : ℝ) ≤ σ * n) ∧
      ∀ x : Fin m → ℝ, ∑ j, (E *ᵥ x) j ^ 2 ≤ ∑ j, (D *ᵥ x) j ^ 2}
  let A (E : Matrix (Fin n) (Fin m) ℝ) := frobeniusEncode (E * P * Eᵀ)
  have hN : k + r = n := by simpa using Fintype.card_congr e
  have hn : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hU : Continuous U := continuous_frameConjugate_right _
  have hUn : Continuous (fun u => (n : ℝ) • U u) := by
    change Continuous ((n : ℝ) • U)
    exact hU.const_smul _
  have hZ : Continuous Z := continuous_frobeniusEncode.comp (hUn.sub continuous_const)
  have hA : Continuous A := by
    refine continuous_frobeniusEncode.comp (continuous_pi fun i => continuous_pi fun j => ?_)
    change Continuous (fun E : Matrix (Fin n) (Fin m) ℝ =>
      ∑ b, (∑ l, E i l * P l b) * E j b)
    fun_prop
  have hscale (u : OrthogonalFrame n) :
      Z u = (n : ℝ) • frobeniusEncode (U u - α • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    dsimp only [Z]
    rw [← frobeniusEncode_smul, smul_sub, smul_smul]
    have hα : (n : ℝ) * α = (k : ℝ) := by dsimp [α]; field_simp
    rw [hα]
  have htest (u : OrthogonalFrame n) (E : Matrix (Fin n) (Fin m) ℝ) :
      (n : ℝ) * ξ < ⟪A E, Z u⟫_ℝ ↔ ξ < ⟪frobeniusEncode (U u - α • 1), A E⟫_ℝ := by
    rw [hscale, real_inner_smul_right, real_inner_comm (A E), mul_lt_mul_iff_right₀ hn']
  have hbad : {u | ¬ CenteredSparseProjectionGramBound (U u) P D σ α ξ} =
      {u | ∃ E ∈ S, (n : ℝ) * ξ < ⟪A E, Z u⟫_ℝ} := by
    ext u
    simp only [Set.mem_ofPred_eq, CenteredSparseProjectionGramBound, htest, S, A, not_forall, not_le]
    aesop
  rw [hbad]
  have hInt (s : Finset (Matrix (Fin n) (Fin m) ℝ)) (hs : (↑s : Set _) ⊆ S) :
      (∫ u, finiteSupportPositivePart (fun i : s => A i.val) a (Z u) ∂μ) ≤
        (n : ℝ) * projectionErrorBound σ m n := by
    have h := integral_haarProjection_finiteFamily_le hk e P D hP hPcontract hD hσ hsmall
      (fun i : s => i.val) (fun i => (hs i.property).1.le)
      (fun i => (hs i.property).2.1) (fun i => (hs i.property).2.2)
    simpa [mul_comm] using (div_le_iff₀ hn').1 h
  have hac : a < (n : ℝ) * ξ :=
    mul_lt_mul_of_pos_left (by linarith) hn'
  have h := (measure_exists_inner_gt_le_of_integral_finiteSupportPositivePart μ S A Z hA hZ.measurable
    (hZ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace Z)) hac hInt).2
  have heq : (n : ℝ) * ξ - a = (n : ℝ) * (ξ / 2) := by dsimp [a]; ring
  rwa [heq, mul_div_mul_left _ _ hn'.ne'] at h

private theorem tendsto_projectionErrorBound (σ : ℝ) (m : ℕ) :
    Tendsto (projectionErrorBound σ m) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have he : Tendsto (comparatorError σ m) atTop (𝓝 0) :=
    tendsto_sparseGaussianWidth_excess_bound m σ 2
  change Tendsto (fun n => 52 * comparatorError σ m n +
    4 * comparatorThreshold σ * Real.sqrt n * (1 / 4 : ℝ) ^ n) atTop (𝓝 0)
  simpa only [mul_assoc, mul_zero, add_zero] using
    (he.const_mul (52 : ℝ)).add (hsqrt.const_mul (4 * comparatorThreshold σ))

/-- The sparse centered projection bound holds with probability tending to one
for any fixed target projection and Gram majorant. -/
theorem exists_orthogonalHaar_sparseGram_probability {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ σ : ℝ, 0 < σ ∧
    ∀ {m} (Q : Submodule ℝ (Hilb ℝ m)) (D : Matrix (Fin m) (Fin m) ℝ),
      ‖frobeniusEncode D‖ ^ 2 ≤ 2 →
      ∀ {k r N : ℕ → ℕ} (e : ∀ n, Fin (k n) ⊕ Fin (r n) ≃ Fin (N n)),
        Tendsto N atTop atTop → (∀ᶠ n in atTop, 0 < k n) →
        Tendsto (fun n => orthogonalHaar (N n) {u | ¬ CenteredSparseProjectionGramBound
            (u.val * matrixPadLeft (e n) 1 * star u.val) (submoduleProjectionMatrix Q) D σ
            ((k n : ℝ) / (N n : ℝ)) ξ}) atTop (𝓝 0) := by
  have hcont : Continuous comparatorThreshold := by
    unfold comparatorThreshold
    fun_prop
  have hT : Tendsto (fun σ => 48 * comparatorThreshold σ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [comparatorThreshold] using ((hcont.tendsto 0).const_mul (48 : ℝ)).mono_left nhdsWithin_le_nhds
  obtain ⟨σ, hσ, hsmall⟩ := ((show ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ), 0 < σ from self_mem_nhdsWithin).and
    ((tendsto_order.1 hT).2 (ξ / 2) (by positivity))).exists
  refine ⟨σ, hσ, ?_⟩
  intro m Q D hD k r N e hN hk
  have hlim : Tendsto (fun n => ENNReal.ofReal (projectionErrorBound σ m (N n) / (ξ / 2)))
      atTop (𝓝 0) := by
    have hReal : Tendsto (fun n => projectionErrorBound σ m (N n) / (ξ / 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_div] using
        (((tendsto_projectionErrorBound σ m).comp hN).div_const (ξ / 2))
    change Tendsto (ENNReal.ofReal ∘ fun n => projectionErrorBound σ m (N n) / (ξ / 2)) atTop (𝓝 0)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hk] with n hn
  exact orthogonalHaar_bad_centeredSparseProjectionGramBound_le hn (e n) (submoduleProjectionMatrix Q) D
    (transpose_submoduleProjectionMatrix Q) (submoduleProjectionMatrix_mulVec_sq_le Q) hD hσ.le hξ hsmall.le

end ScalarPlusNuclear.Proofs
