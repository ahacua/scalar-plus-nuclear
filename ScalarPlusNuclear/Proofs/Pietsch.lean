import ScalarPlusNuclear.Proofs.PietschGram
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section

open Set Topology
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def gramEval (x y : E) : PietschPairing E →ₗ[ℝ] ℝ := LinearMap.proj (x,y)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem continuous_gramEval (x y : E) : Continuous (gramEval x y) := continuous_apply _

private theorem gram_eq_zero {q : PietschPairing E} (hq : q ∈ pietschGramHull E)
    (L : PietschPairing E →ₗ[ℝ] ℝ) (hL : Continuous L)
    (h : ∀ f : Dual ℝ E, ‖f‖ ≤ 1 → L (dualGram f) = 0) : L q = 0 :=
  LinearMap.mem_ker.mp (pietschGramHull_subset (LinearMap.ker L) (LinearMap.ker L).convex
    (by exact isClosed_singleton.preimage hL) h hq)

private theorem gram_le {q : PietschPairing E} (hq : q ∈ pietschGramHull E)
    (L : PietschPairing E →ₗ[ℝ] ℝ) (hL : Continuous L) (a : ℝ)
    (h : ∀ f : Dual ℝ E, ‖f‖ ≤ 1 → L (dualGram f) ≤ a) : L q ≤ a :=
  pietschGramHull_subset (L ⁻¹' Iic a) ((convex_Iic a).linear_preimage L)
    (isClosed_Iic.preimage hL) h hq

private theorem gram_symmetry {q : PietschPairing E} (hq : q ∈ pietschGramHull E)
    (x y : E) : q (x,y) = q (y,x) := by
  apply sub_eq_zero.mp
  exact gram_eq_zero hq (gramEval x y - gramEval y x)
    ((continuous_gramEval x y).sub (continuous_gramEval y x)) (fun f _ => by
      change f x * f y - f y * f x = 0
      ring)

private theorem gram_add_left {q : PietschPairing E} (hq : q ∈ pietschGramHull E)
    (x y z : E) : q (x + y,z) = q (x,z) + q (y,z) := by
  apply sub_eq_zero.mp
  exact gram_eq_zero hq (gramEval (x+y) z - (gramEval x z + gramEval y z))
    ((continuous_gramEval _ _).sub ((continuous_gramEval _ _).add (continuous_gramEval _ _)))
    (fun f _ => by
      change f (x+y) * f z - (f x * f z + f y * f z) = 0
      rw [map_add]
      ring)

private theorem gram_smul_left {q : PietschPairing E} (hq : q ∈ pietschGramHull E)
    (a : ℝ) (x y : E) : q (a • x,y) = a * q (x,y) := by
  apply sub_eq_zero.mp
  exact gram_eq_zero hq (gramEval (a • x) y - a • gramEval x y)
    ((continuous_gramEval _ _).sub ((continuous_gramEval _ _).const_mul _))
    (fun f _ => by
      change f (a • x) * f y - a * (f x * f y) = 0
      rw [map_smul, smul_eq_mul]
      ring)

private theorem gram_nonneg {q : PietschPairing E} (hq : q ∈ pietschGramHull E)
    (x : E) : 0 ≤ q (x,x) := by
  have h := gram_le hq (-gramEval x x) (continuous_gramEval _ _).neg 0 (fun f _ => by
    change -(f x * f x) ≤ 0
    exact neg_nonpos.mpr (mul_self_nonneg _))
  exact neg_nonpos.mp h

private theorem gram_summing {q : PietschPairing E} (hq : q ∈ pietschGramHull E)
    {d : ℕ} (L : Hilb ℝ d →L[ℝ] E) (hL : ‖L‖ ≤ 1) :
    (∑ i, q (L (unitVec ℝ i), L (unitVec ℝ i))) ≤ 1 := by
  let Λ : PietschPairing E →ₗ[ℝ] ℝ := ∑ i, gramEval (L (unitVec ℝ i)) (L (unitVec ℝ i))
  have hc : Continuous Λ := by
    have hfun : (Λ : PietschPairing E → ℝ) =
        (fun p => ∑ i, gramEval (L (unitVec ℝ i)) (L (unitVec ℝ i)) p) := by
      funext p
      simp only [Λ, LinearMap.sum_apply]
    rw [hfun]
    exact continuous_finsetSum Finset.univ (fun i _ =>
      continuous_gramEval (L (unitVec ℝ i)) (L (unitVec ℝ i)))
  have h := gram_le hq Λ hc 1 (fun f hf => by
    have hnorm : ‖f.comp L‖ ≤ 1 := (f.opNorm_comp_le L).trans
      ((mul_le_mul hf hL (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [one_pow, (EuclideanSpace.basisFun (Fin d) ℝ).norm_dual (f.comp L)] at hsq
    simpa only [Λ, LinearMap.sum_apply, gramEval, dualGram, LinearMap.proj_apply, ← sq,
      EuclideanSpace.basisFun_apply, unitVec, ContinuousLinearMap.comp_apply] using hsq)
  simpa only [Λ, LinearMap.sum_apply, gramEval, LinearMap.proj_apply] using h

/-- A real Hilbert space with its completeness and normed-space instances. -/
structure RealHilbertSpace where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℝ carrier]
  [completeSpace : CompleteSpace carrier]

attribute [instance] RealHilbertSpace.normedAddCommGroup RealHilbertSpace.innerProductSpace
  RealHilbertSpace.completeSpace

private def GramCopy (E : Type) : Type := E

private instance {V : Type} [AddCommGroup V] : AddCommGroup (GramCopy V) :=
  inferInstanceAs (AddCommGroup V)

private instance {V : Type} [AddCommGroup V] [Module ℝ V] : Module ℝ (GramCopy V) :=
  inferInstanceAs (Module ℝ V)

/-- Factor a real 2-summing map through a Hilbert space, preserving a given
positive 2-summing bound on the first factor. -/
theorem real_pietsch_factorization [CompleteSpace F] (S : E →L[ℝ] F)
    {B : ℝ} (hB : 0 < B) (hS : PiTwoBound S B) :
    ∃ (H : RealHilbertSpace) (A : E →L[ℝ] H.carrier) (V : H.carrier →L[ℝ] F),
      PiTwoBound A B ∧ ‖V‖ ≤ 1 ∧ V.comp A = S := by
  obtain ⟨q,hq,hdom⟩ := exists_dominating_gram hB hS
  let P := GramCopy E
  let core : PreInnerProductSpace.Core ℝ P :=
    { inner := fun x y => q ((show E from x),(show E from y))
      conj_inner_symm := fun x y => gram_symmetry hq y x
      re_inner_nonneg := fun x => gram_nonneg hq x
      add_left := fun x y z => gram_add_left hq x y z
      smul_left := fun x y a => gram_smul_left hq a x y }
  let _ : PreInnerProductSpace.Core ℝ P := core
  let _ : SeminormedAddCommGroup P := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ P := InnerProductSpace.ofCore core
  let Q := SeparationQuotient P
  let H := UniformSpace.Completion Q
  let e : E ≃ₗ[ℝ] P := LinearEquiv.refl ℝ E
  let j : E →ₗ[ℝ] H :=
    (UniformSpace.Completion.toComplL : Q →L[ℝ] H).toLinearMap.comp
      ((SeparationQuotient.mkCLM ℝ P).toLinearMap.comp e.toLinearMap)
  have hj (x : E) : ‖j x‖ ^ 2 = q (x,x) := by
    change ‖((SeparationQuotient.mk (e x) : Q) : H)‖ ^ 2 = _
    rw [UniformSpace.Completion.norm_coe]
    change ‖e x‖ ^ 2 = _
    exact norm_sq_eq_re_inner (𝕜 := ℝ) (e x)
  have hjBound (x : E) : ‖j x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((hj x).trans_le (pietschGram_diag_le hq x))
  have hjDense : DenseRange j := by
    apply (UniformSpace.Completion.denseRange_coe (α := Q)).mono
    rintro _ ⟨z,rfl⟩
    obtain ⟨p,rfl⟩ := SeparationQuotient.surjective_mk z
    obtain ⟨x,rfl⟩ := e.surjective p
    exact ⟨x,rfl⟩
  have hSbound (x : E) : ‖S x‖ ≤ B * ‖j x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB.le (norm_nonneg _))).mp
    rw [mul_pow, hj]
    exact hdom x
  let A₀ := j.mkContinuous 1 hjBound
  let A := B • A₀
  let V₀ := S.toLinearMap.extendOfNorm j
  let V := B⁻¹ • V₀
  refine ⟨{ carrier := H }, A, V, ?_, ?_, ?_⟩
  · refine ⟨hB.le, ?_⟩
    intro d L hL
    apply Real.sqrt_le_iff.mpr
    refine ⟨hB.le, ?_⟩
    change (∑ i, ‖B • j (L (unitVec ℝ i))‖ ^ 2) ≤ B ^ 2
    simp only [norm_smul, Real.norm_of_nonneg hB.le, mul_pow, hj, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (gram_summing hq L hL)
  · change ‖V‖ ≤ 1
    refine V.opNorm_le_bound zero_le_one fun x => ?_
    change ‖B⁻¹ • V₀ x‖ ≤ 1 * ‖x‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB.le), one_mul]
    calc
      _ ≤ B⁻¹ * (B * ‖x‖) := mul_le_mul_of_nonneg_left
        (LinearMap.norm_extendOfNorm_apply_le hjDense B hSbound x) (inv_nonneg.mpr hB.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]
  · ext x
    change B⁻¹ • V₀ (B • j x) = S x
    rw [map_smul, smul_smul, inv_mul_cancel₀ hB.ne', one_smul]
    exact LinearMap.extendOfNorm_eq hjDense ⟨B,hSbound⟩ x

/-- Realize a fixed Gram form in a complete Hilbert space with dense image. -/
theorem exists_hilbert_of_gram {q : PietschPairing E} (hq : q ∈ pietschGramHull E) :
    ∃ (H : RealHilbertSpace) (J : E →L[ℝ] H.carrier),
      DenseRange J ∧ ‖J‖ ≤ 1 ∧ ∀ x y, ⟪J x, J y⟫_ℝ = q (x, y) := by
  let P := GramCopy E
  let core : PreInnerProductSpace.Core ℝ P :=
    { inner := fun x y => q ((show E from x), (show E from y))
      conj_inner_symm := fun x y => gram_symmetry hq y x
      re_inner_nonneg := fun x => gram_nonneg hq x
      add_left := fun x y z => gram_add_left hq x y z
      smul_left := fun x y a => gram_smul_left hq a x y }
  let _ : PreInnerProductSpace.Core ℝ P := core
  let _ : SeminormedAddCommGroup P := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ P := InnerProductSpace.ofCore core
  let Q := SeparationQuotient P
  let H := UniformSpace.Completion Q
  let e : E ≃ₗ[ℝ] P := LinearEquiv.refl ℝ E
  let j : E →ₗ[ℝ] H :=
    (UniformSpace.Completion.toComplL : Q →L[ℝ] H).toLinearMap.comp
      ((SeparationQuotient.mkCLM ℝ P).toLinearMap.comp e.toLinearMap)
  have hinner (x y : E) : ⟪j x, j y⟫_ℝ = q (x, y) := by
    change ⟪((SeparationQuotient.mk (e x) : Q) : H), ((SeparationQuotient.mk (e y) : Q) : H)⟫_ℝ = _
    rw [UniformSpace.Completion.inner_coe]
    rfl
  have hj (x : E) : ‖j x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), hinner]
    exact pietschGram_diag_le hq x
  let J := j.mkContinuous 1 hj
  refine ⟨⟨H⟩, J, ?_, J.opNorm_le_bound zero_le_one hj, hinner⟩
  apply (UniformSpace.Completion.denseRange_coe (α := Q)).mono
  rintro _ ⟨z, rfl⟩
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk z
  obtain ⟨x, rfl⟩ := e.surjective p
  exact ⟨x, rfl⟩

end ScalarPlusNuclear.Proofs
