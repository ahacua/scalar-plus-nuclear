import ScalarPlusNuclear.Consequences
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

noncomputable section

open scoped TensorProduct

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

def HasBoundedEigenblocks (T : Operators 𝕜 X) (p : ℝ) : Prop :=
  ∃ B : ℝ, ∀ (z₀ : 𝕜), z₀ ≠ 0 → ∀ U : Submodule 𝕜 X, FiniteDimensional 𝕜 U →
    (∀ x ∈ U, T x = z₀ • x) → (Module.finrank 𝕜 U : ℝ) * ‖z₀‖ ^ p ≤ B

private theorem eigenspace_weight_bound {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (T : Module.End ℂ Z) (p : ℝ) (h : EigenvaluesInLp T p) (z₀ : ℂ) (hnonzero : z₀ ≠ 0)
    (U : Submodule ℂ Z) (_hU : FiniteDimensional ℂ U)
    (hE : ∀ x ∈ U, T x = z₀ • x) :
    (Module.finrank ℂ U : ℝ) * ‖z₀‖ ^ p ≤
      ∑' z : {z : ℂ // z ≠ 0},
        (Module.finrank ℂ (Module.End.maxGenEigenspace T z.val) : ℝ) * ‖z.val‖ ^ p := by
  let _ := h.1 z₀ hnonzero
  have hinc : U ≤ T.maxGenEigenspace z₀ := fun x hx =>
    Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr (hE x hx))
  have hd : (Module.finrank ℂ U : ℝ) ≤ Module.finrank ℂ (T.maxGenEigenspace z₀) :=
    Nat.cast_le.mpr (Submodule.finrank_mono hinc)
  exact (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (norm_nonneg _) _)).trans
    (h.2.le_tsum ⟨z₀, hnonzero⟩ (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)))

theorem boundedEigenblocks_of_eigenvaluesInLp {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Operators ℂ Z} {p : ℝ} (h : EigenvaluesInLp T.toLinearMap p) :
    HasBoundedEigenblocks T p :=
  ⟨_, fun z₀ hnonzero U hU hE => eigenspace_weight_bound _ _ h z₀ hnonzero U hU hE⟩

theorem boundedEigenblocks_of_realEigenvaluesInLp {Z : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {T : Operators ℝ Z} {p : ℝ} (h : RealEigenvaluesInLp T p) :
    HasBoundedEigenblocks T p := by
  let A := T.toLinearMap.baseChange ℂ
  refine ⟨∑' z : {z : ℂ // z ≠ 0},
    (Module.finrank ℂ (Module.End.maxGenEigenspace A z.val) : ℝ) * ‖z.val‖ ^ p, ?_⟩
  intro z₀ hnonzero U hU hE
  let L := U.subtype.baseChange ℂ
  have hL : Function.Injective L :=
    Module.Flat.lTensor_preserves_injective_linearMap U.subtype U.injective_subtype
  have hfin : FiniteDimensional ℂ (LinearMap.range L) := LinearMap.finiteDimensional_range _
  have he (z : ℂ ⊗[ℝ] U) : A (L z) = (z₀ : ℂ) • L z := by
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [A, L, LinearMap.baseChange_tmul, Submodule.subtype_apply]
      change a ⊗ₜ[ℝ] T x.val = (z₀ : ℂ) • (a ⊗ₜ[ℝ] x.val)
      rw [hE x.val x.property, TensorProduct.tmul_smul]
      exact (algebraMap_smul ℂ z₀ _).symm
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  let eqv := LinearEquiv.ofInjective L hL
  have hrange : Module.finrank ℂ (LinearMap.range L) = Module.finrank ℝ U :=
    eqv.finrank_eq.symm.trans Module.finrank_baseChange
  have he' (x : ℂ ⊗[ℝ] Z) (hx : x ∈ LinearMap.range L) : A x = (z₀ : ℂ) • x := by
    obtain ⟨z, rfl⟩ := hx
    exact he z
  have hnonzero' : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnonzero
  simpa only [hrange, Complex.norm_real, Real.norm_eq_abs] using
    eigenspace_weight_bound A p h (z₀ : ℂ) hnonzero' (LinearMap.range L) hfin he'

end ScalarPlusNuclear.Proofs
