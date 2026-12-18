import ScalarPlusNuclear.Proofs.SignedPermutationAverage
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Set MeasureTheory
open scoped Matrix BigOperators

namespace ScalarPlusNuclear.Proofs

/-- Orthogonal conjugation on square coordinate matrices. -/
def frameConjugate {n : ℕ} (u : OrthogonalFrame n) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  u.val * B * star u.val

theorem frameConjugate_mul {n : ℕ} (u v : OrthogonalFrame n)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    frameConjugate u (frameConjugate v B) = frameConjugate (u * v) B := by
  simp [frameConjugate, star_mul, Matrix.mul_assoc]

theorem frameConjugate_smul {n : ℕ} (u : OrthogonalFrame n) (t : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    frameConjugate u (t • B) = t • frameConjugate u B := by
  simp [frameConjugate]

private def frameConjugateRatLinear {n : ℕ} (u : OrthogonalFrame n) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℚ≥0] Matrix (Fin n) (Fin n) ℝ where
  toFun := frameConjugate u
  map_add' A B := by simp [frameConjugate, Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp [frameConjugate]

theorem continuous_frameConjugate_right {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun u : OrthogonalFrame n => frameConjugate u B) := by
  have hu : Continuous (fun u : OrthogonalFrame n => (u.val : Matrix (Fin n) (Fin n) ℝ)) :=
    continuous_subtype_val
  exact (hu.mul continuous_const).mul (continuous_star.comp hu)

theorem continuous_frameConjugate {n : ℕ} :
    Continuous (Function.uncurry (frameConjugate (n := n))) := by
  have hu : Continuous (fun p : OrthogonalFrame n × Matrix (Fin n) (Fin n) ℝ => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact (hu.mul continuous_snd).mul (continuous_star.comp hu)

private theorem integral_frameConjugate_mul_right {n : ℕ}
    (v : OrthogonalFrame n) (B C : Matrix (Fin n) (Fin n) ℝ)
    {Φ : Matrix (Fin n) (Fin n) ℝ → ℝ} (hΦ : Continuous Φ) :
    (∫ u, Φ (frameConjugate (u * v) B - C) ∂orthogonalHaar n) =
      ∫ u, Φ (frameConjugate u B - C) ∂orthogonalHaar n := by
  have hC : Continuous (fun u : OrthogonalFrame n => Φ (frameConjugate u B - C)) :=
    hΦ.comp ((continuous_frameConjugate_right B).sub continuous_const)
  rw [← integral_map (orthogonalHaar_mul_right v).measurable.aemeasurable
    hC.aestronglyMeasurable, (orthogonalHaar_mul_right v).map_eq]

private theorem convexOn_fintype_expect_le {ι V : Type*} [Fintype ι] [Nonempty ι]
    [AddCommGroup V] [Module ℝ V] [Module ℚ≥0 V]
    (Φ : V → ℝ) (hΦ : ConvexOn ℝ univ Φ) (X : ι → V) :
    Φ (𝔼 i, X i) ≤ 𝔼 i, Φ (X i) := by
  have havg : (𝔼 i, X i) = ∑ i, (Fintype.card ι : ℝ)⁻¹ • X i := by
    rw [Finset.expect, Finset.card_univ, ← Finset.smul_sum]
    simpa only [NNRat.cast_id, NNRat.cast_inv, NNRat.cast_natCast] using
      nnratCast_smul_eq ℚ≥0 ℝ ((Fintype.card ι : ℚ≥0)⁻¹) (∑ i, X i)
  rw [havg, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by simp
  simpa only [smul_eq_mul, ← Finset.mul_sum] using
    hΦ.map_sum_le (t := Finset.univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
      (p := X) (fun _ _ => by positivity) (by simp [hcard]) (by simp)

private theorem integral_fintype_expect {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hX : ∀ i, Integrable (X i) μ) :
    (∫ ω, 𝔼 i, X i ω ∂μ) = 𝔼 i, ∫ ω, X i ω ∂μ := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun i _ => hX i)]

/-- The Haar average of a convex observable of a matrix supported on a
coordinate block dominates the average of the same observable of its scalar
trace-per-coordinate replacement on that block. -/
theorem integral_frameConjugate_matrixPadLeft_trace_le {k r n : ℕ}
    (e : Fin k ⊕ Fin r ≃ Fin n) (A : Matrix (Fin k) (Fin k) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) {Φ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hΦ : ConvexOn ℝ univ Φ) (hcΦ : Continuous Φ) :
    (∫ u, Φ (frameConjugate u ((A.trace / (k : ℝ)) • matrixPadLeft e 1) - C)
      ∂orthogonalHaar n) ≤
      ∫ u, Φ (frameConjugate u (matrixPadLeft e A) - C) ∂orthogonalHaar n := by
  let F (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) (u : OrthogonalFrame n) :=
    frameConjugate (u * signedPermutationFrame e p ε) (matrixPadLeft e A) - C
  have hm (u : OrthogonalFrame n) :
      (𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool, F p ε u) =
      frameConjugate u ((A.trace / (k : ℝ)) • matrixPadLeft e 1) - C := by
    have hconj (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) :
        F p ε u = frameConjugateRatLinear u
          (frameConjugate (signedPermutationFrame e p ε) (matrixPadLeft e A)) - C := by
      change frameConjugate (u * signedPermutationFrame e p ε) (matrixPadLeft e A) - C =
        frameConjugate u (frameConjugate (signedPermutationFrame e p ε) (matrixPadLeft e A)) - C
      rw [frameConjugate_mul]
    simp_rw [hconj, Finset.expect_sub_distrib, Fintype.expect_const, ← map_expect]
    rw [show (𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool,
        frameConjugate (signedPermutationFrame e p ε) (matrixPadLeft e A)) = _ from
      expect_signedPermutationFrame_conj e A, matrixPadLeft_smul]
    rfl
  have hpoint (u : OrthogonalFrame n) :
      Φ (frameConjugate u ((A.trace / (k : ℝ)) • matrixPadLeft e 1) - C) ≤
        𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool, Φ (F p ε u) := by
    rw [← hm u]
    exact (convexOn_fintype_expect_le Φ hΦ (fun p => 𝔼 ε, F p ε u)).trans
      (Finset.expect_le_expect fun p _ => convexOn_fintype_expect_le Φ hΦ (fun ε => F p ε u))
  have hcont (p : Equiv.Perm (Fin k)) (ε : Fin k → Bool) :
      Continuous (fun u => Φ (F p ε u)) :=
    (hcΦ.comp ((continuous_frameConjugate_right (matrixPadLeft e A)).sub continuous_const)).comp
      (continuous_mul_const _)
  have hleft : Integrable (fun u => Φ
      (frameConjugate u ((A.trace / (k : ℝ)) • matrixPadLeft e 1) - C)) (orthogonalHaar n) :=
    (hcΦ.comp ((continuous_frameConjugate_right _).sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hright (p : Equiv.Perm (Fin k)) :
      Integrable (fun u => 𝔼 ε : Fin k → Bool, Φ (F p ε u)) (orthogonalHaar n) := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum _ fun ε _ =>
      (hcont p ε).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).div_const _
  have hright' : Integrable (fun u => 𝔼 p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool,
      Φ (F p ε u)) (orthogonalHaar n) := by
    rw [show (fun u : OrthogonalFrame n => 𝔼 p : Equiv.Perm (Fin k),
      𝔼 ε : Fin k → Bool, Φ (F p ε u)) = fun u =>
        (∑ p : Equiv.Perm (Fin k), 𝔼 ε : Fin k → Bool, Φ (F p ε u)) /
          Fintype.card (Equiv.Perm (Fin k)) from funext fun _ => Fintype.expect_eq_sum_div_card _]
    exact (integrable_finsetSum _ fun p _ => hright p).div_const _
  refine (integral_mono hleft hright' hpoint).trans_eq ?_
  rw [integral_fintype_expect _ hright]
  have hinner (p : Equiv.Perm (Fin k)) :
      (∫ u, 𝔼 ε : Fin k → Bool, Φ (F p ε u) ∂orthogonalHaar n) =
      ∫ u, Φ (frameConjugate u (matrixPadLeft e A) - C) ∂orthogonalHaar n := by
    rw [integral_fintype_expect _ fun ε =>
      (hcont p ε).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    simp_rw [F, integral_frameConjugate_mul_right _ _ _ hcΦ, Fintype.expect_const]
  simp_rw [hinner, Fintype.expect_const]

theorem trace_frameConjugate {n : ℕ} (u : OrthogonalFrame n)
    (A : Matrix (Fin n) (Fin n) ℝ) : (frameConjugate u A).trace = A.trace := by
  rw [frameConjugate, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    (Unitary.mem_iff.mp u.property).1, Matrix.one_mul]

/-- The Haar trace comparison for any integrable random matrix that can
pointwise be conjugated into the prescribed block. The conjugating frames
need not be selected measurably. -/
theorem integral_frameConjugate_expected_trace_le {k r n : ℕ}
    (e : Fin k ⊕ Fin r ≃ Fin n) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) {Φ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hΦ : ConvexOn ℝ univ Φ) (hcΦ : Continuous Φ)
    (ht : Integrable (fun x => (G x).trace) μ)
    (hblock : ∀ᵐ x ∂μ, ∃ v : OrthogonalFrame n, ∃ A : Matrix (Fin k) (Fin k) ℝ,
      G x = frameConjugate v (matrixPadLeft e A))
    (hL : Integrable (fun p : OrthogonalFrame n × Ω =>
      Φ (frameConjugate p.1 (((G p.2).trace / (k : ℝ)) • matrixPadLeft e 1) - C))
      ((orthogonalHaar n).prod μ))
    (hR : Integrable (fun p : OrthogonalFrame n × Ω =>
      Φ (frameConjugate p.1 (G p.2) - C)) ((orthogonalHaar n).prod μ)) :
    (∫ u, Φ (frameConjugate u (((∫ x, (G x).trace ∂μ) / (k : ℝ)) • matrixPadLeft e 1) - C)
      ∂orthogonalHaar n) ≤ ∫ u, ∫ x, Φ (frameConjugate u (G x) - C) ∂μ ∂orthogonalHaar n := by
  let P : Matrix (Fin n) (Fin n) ℝ := matrixPadLeft e 1
  let T (x : Ω) := (G x).trace / (k : ℝ)
  let F (u : OrthogonalFrame n) (x : Ω) := Φ (frameConjugate u (T x • P) - C)
  let H (u : OrthogonalFrame n) (x : Ω) := Φ (frameConjugate u (G x) - C)
  let J (u : OrthogonalFrame n) := Φ (frameConjugate u ((∫ x, T x ∂μ) • P) - C)
  have hJ : Integrable J (orthogonalHaar n) :=
    (hcΦ.comp ((continuous_frameConjugate_right _).sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hJL : (∫ u, J u ∂orthogonalHaar n) ≤ ∫ u, ∫ x, F u x ∂μ ∂orthogonalHaar n := by
    refine integral_mono_ae hJ hL.integral_prod_left ?_
    filter_upwards [hL.prod_right_ae] with u hu
    let L : ℝ →ᵃ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      (LinearMap.toSpanSingleton ℝ _ (frameConjugate u P)).toAffineMap - AffineMap.const ℝ ℝ C
    have hLapp (t : ℝ) : L t = frameConjugate u (t • P) - C := by
      rw [frameConjugate_smul]
      rfl
    have hconv : ConvexOn ℝ univ (Φ ∘ L) := by simpa using hΦ.comp_affineMap L
    have hcont : Continuous (Φ ∘ L) := by
      change Continuous (fun t : ℝ => Φ (L t))
      simp_rw [hLapp, frameConjugate_smul]
      exact hcΦ.comp ((continuous_id.smul continuous_const).sub continuous_const)
    have hJensen := hconv.map_integral_le hcont.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun x => mem_univ (T x)) (ht.div_const _)
      (show Integrable ((Φ ∘ L) ∘ T) μ by simpa [Function.comp_def, hLapp, F] using hu)
    simpa [Function.comp_def, hLapp, J, F] using hJensen
  have hAt : ∀ᵐ x ∂μ, (∫ u, F u x ∂orthogonalHaar n) ≤ ∫ u, H u x ∂orthogonalHaar n := by
    filter_upwards [hblock] with x hx
    obtain ⟨v,A,hA⟩ := hx
    have heq : (G x).trace = A.trace := by
      rw [hA, trace_frameConjugate, trace_matrixPadLeft]
    change (∫ u, Φ (frameConjugate u (((G x).trace / (k : ℝ)) • P) - C) ∂orthogonalHaar n) ≤
      ∫ u, Φ (frameConjugate u (G x) - C) ∂orthogonalHaar n
    rw [heq, hA]
    simp_rw [frameConjugate_mul, integral_frameConjugate_mul_right _ _ _ hcΦ]
    exact integral_frameConjugate_matrixPadLeft_trace_le e A C hΦ hcΦ
  change (∫ u, Φ
    (frameConjugate u (((∫ x, (G x).trace ∂μ) / (k : ℝ)) • P) - C) ∂orthogonalHaar n) ≤
    ∫ u, ∫ x, H u x ∂μ ∂orthogonalHaar n
  simp_rw [← integral_div]
  change (∫ u, J u ∂orthogonalHaar n) ≤ _
  refine hJL.trans ?_
  rw [integral_integral_swap (f := F) hL, integral_integral_swap (f := H) hR]
  exact integral_mono_ae hL.integral_prod_right hR.integral_prod_right hAt

end ScalarPlusNuclear.Proofs
