import ScalarPlusNuclear.Proofs.QuotientOperator
import ScalarPlusNuclear.Proofs.TraceReduction
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem extend_operator_over_hilbert_sum {d : ℕ}
    (P Q : Submodule ℝ X) (hPQ : P ≤ Q) (J : Hilb ℝ d →L[ℝ] X)
    (hspan : Q = P ⊔ LinearMap.range J.toLinearMap)
    (hnorm : ∀ x ∈ P, ∀ h, ‖x + J h‖ = ‖x‖ + ‖h‖)
    (F : P →L[ℝ] Y) {B : ℝ} (hF : ‖F‖ ≤ B) :
    ∃ F' : Q →L[ℝ] Y, ‖F'‖ ≤ B ∧ ∀ x : P, F' (Submodule.inclusion hPQ x) = F x := by
  have hB := (norm_nonneg F).trans hF
  obtain ⟨F', hF', hres⟩ := assemble_operator_on_sum J.toLinearMap hspan F.toLinearMap 0 hB
    (fun x z => by
      change ‖F x + (0 : Hilb ℝ d →ₗ[ℝ] Y) z‖ ≤ B * ‖x.val + J z‖
      rw [LinearMap.zero_apply, add_zero, hnorm x.val x.property]
      exact (F.le_of_opNorm_le hF x).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg z)) hB))
  refine ⟨F', hF', ?_⟩
  intro x
  have hx : x.val + J.toLinearMap 0 ∈ Q := by simpa using hPQ x.property
  have heq : (⟨x.val + J.toLinearMap 0, hx⟩ : Q) = Submodule.inclusion hPQ x :=
    Subtype.ext (by simp)
  have h := hres x 0 hx
  rw [heq, map_zero, add_zero] at h
  exact h

theorem extend_operator_over_later_block {d e : ℕ} (b : ACBlock d) (a : ACBlock e)
    {κ M η B : ℝ} (hb : b.admissible κ) (hκ : 0 < κ)
    (hη : 0 ≤ η) (_hM : 0 ≤ M) (hsmall : M * (2 * η / κ) ≤ 1)
    (hExt : ACBlock.extension b.V a.V M)
    (D : Hilb ℝ d →L[ℝ] X) (P Q : Submodule ℝ X) (hPQ : P ≤ Q)
    (hquot : QuotientStep η b D P Q) (F : P →L[ℝ] a.V) (hF : ‖F‖ ≤ B) :
    ∃ F' : Q →L[ℝ] a.V, ‖F'‖ ≤ B ∧ ∀ x : P, F' (Submodule.inclusion hPQ x) = F x := by
  have hB : 0 ≤ B := (norm_nonneg F).trans hF
  obtain ⟨hD, hDP, C, hspan, hcomp, hnorm⟩ := hquot
  let D₀ := D.codRestrict P hDP
  let G : b.V →ₗ[ℝ] a.V :=
    (η • F.toLinearMap.comp (D₀.toLinearMap.comp (blockAdjointLinear b))).comp b.V.subtype
  have hcoef : 0 ≤ B * (2 * η / κ) :=
    mul_nonneg hB (div_nonneg (mul_nonneg (by norm_num) hη) hκ.le)
  have hG (v : b.V) : ‖G v‖ ≤ (B * (2 * η / κ)) * meanL1 v.val := by
    change ‖η • F (D₀ (b.adjoint v.val))‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hη]
    calc
      η * ‖F (D₀ (b.adjoint v.val))‖ ≤ η * (B * ‖D (b.adjoint v.val)‖) :=
        mul_le_mul_of_nonneg_left (F.le_of_opNorm_le hF _) hη
      _ ≤ η * (B * (2 * (meanL1 v.val / κ))) := by
        apply mul_le_mul_of_nonneg_left _ hη
        apply mul_le_mul_of_nonneg_left _ hB
        exact (D.le_of_opNorm_le hD _).trans
          (mul_le_mul_of_nonneg_left (adjoint_le_meanL1_div b hb hκ v.property) (by norm_num))
      _ = _ := by ring
  obtain ⟨p, hp, hpB⟩ := hExt G (B * (2 * η / κ)) hcoef hG
  have hpB' (z : Coordinates b.N) : ‖p z‖ ≤ B * meanL1 z := by
    refine (hpB z).trans ?_
    have hmul := mul_le_mul_of_nonneg_left hsmall hB
    rw [mul_one] at hmul
    apply mul_le_mul_of_nonneg_right _ (meanL1_nonneg z)
    calc
      M * (B * (2 * η / κ)) = B * (M * (2 * η / κ)) := by ring
      _ ≤ B := hmul
  have hglue (v : b.V) (hv : C v.val ∈ P) : p v.val = F ⟨C v.val, hv⟩ := by
    rw [hp]
    change η • F (D₀ (b.adjoint v.val)) = _
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    exact (hcomp _ v.property).symm
  obtain ⟨F', hF', hres⟩ := glue_quotient_operator C hspan hDP hcomp hnorm F p hF hpB' hglue
  refine ⟨F', hF', ?_⟩
  intro x
  have hx : x.val + C 0 ∈ Q := by simpa using hPQ x.property
  have heq : (⟨x.val + C 0, hx⟩ : Q) = Submodule.inclusion hPQ x :=
    Subtype.ext (by simp)
  have h := hres x 0 hx
  rw [heq, map_zero, add_zero] at h
  exact h

theorem extend_operator_over_annihilated_block {d : ℕ} (b : ACBlock d) {η B : ℝ}
    (D : Hilb ℝ d →L[ℝ] X) (P Q : Submodule ℝ X) (hPQ : P ≤ Q)
    (hquot : QuotientStep η b D P Q) (F : P →L[ℝ] Y) (hF : ‖F‖ ≤ B)
    (hzero : KillsRange D F) :
    ∃ F' : Q →L[ℝ] Y, ‖F'‖ ≤ B ∧ ∀ x : P, F' (Submodule.inclusion hPQ x) = F x := by
  have hB := (norm_nonneg F).trans hF
  obtain ⟨_, hDP, C, hspan, hcomp, hnorm⟩ := hquot
  let D₀ := D.codRestrict P hDP
  have hglue (v : b.V) (hv : C v.val ∈ P) :
      (0 : Coordinates b.N →ₗ[ℝ] Y) v.val = F ⟨C v.val, hv⟩ := by
    have heq : (⟨C v.val, hv⟩ : P) = η • D₀ (b.adjoint v.val) := by
      apply Subtype.ext
      exact hcomp _ v.property
    rw [heq, map_smul, hzero _ ⟨b.adjoint v.val, rfl⟩, smul_zero, LinearMap.zero_apply]
  obtain ⟨F', hF', hres⟩ := glue_quotient_operator C hspan hDP hcomp hnorm F 0 hF
    (fun y => by simpa using mul_nonneg hB (meanL1_nonneg y)) hglue
  refine ⟨F', hF', ?_⟩
  intro x
  have hx : x.val + C 0 ∈ Q := by simpa using hPQ x.property
  have heq : (⟨x.val + C 0, hx⟩ : Q) = Submodule.inclusion hPQ x :=
    Subtype.ext (by simp)
  have h := hres x 0 hx
  rw [heq, map_zero, add_zero] at h
  exact h

end ScalarPlusNuclear.Proofs
