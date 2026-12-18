import ScalarPlusNuclear.Consequences
import ScalarPlusNuclear.Proofs.Complexification
import Mathlib.LinearAlgebra.TensorProduct.Lift

noncomputable section

open scoped TensorProduct

namespace ScalarPlusNuclear.Proofs

section Tensor

variable {X Y : Space ℝ} {Z W : Space ℂ}

private def complexTensorMap (a : Complexification X Z) :
    ℂ ⊗[ℝ] X.carrier →ₗ[ℂ] Z.carrier :=
  ({ toFun := a.j
     map_add' := a.add
     map_smul' := a.real_smul } : X.carrier →ₗ[ℝ] Z.carrier).liftBaseChange ℂ

private theorem complexTensorMap_tmul (a : Complexification X Z) (z : ℂ) (x : X.carrier) :
    complexTensorMap a (z ⊗ₜ[ℝ] x) = z • a.j x := rfl

private theorem exists_tensor_coordinates (t : ℂ ⊗[ℝ] X.carrier) :
    ∃ x y : X.carrier, t = (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y := by
  induction t using TensorProduct.inductionOn with
  | tmul c x =>
    refine ⟨c.re • x, c.im • x, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    simp [← Complex.coe_smul, smul_eq_mul, Complex.re_add_im]
  | add t u ht hu =>
    obtain ⟨x₁, y₁, rfl⟩ := ht
    obtain ⟨x₂, y₂, rfl⟩ := hu
    refine ⟨x₁ + x₂, y₁ + y₂, ?_⟩
    simp only [TensorProduct.tmul_add]
    abel

private theorem complexTensorMap_coordinates (a : Complexification X Z) (x y : X.carrier) :
    complexTensorMap a ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) =
      a.j x + Complex.I • a.j y := by
  simp [complexTensorMap_tmul]

/-- The algebraic scalar extension identifies with the given normed complexification. -/
def complexTensorEquiv (a : Complexification X Z) : ℂ ⊗[ℝ] X.carrier ≃ₗ[ℂ] Z.carrier :=
  LinearEquiv.ofBijective (complexTensorMap a) ⟨by
    intro t u h
    obtain ⟨x₁, y₁, rfl⟩ := exists_tensor_coordinates t
    obtain ⟨x₂, y₂, rfl⟩ := exists_tensor_coordinates u
    rw [complexTensorMap_coordinates, complexTensorMap_coordinates] at h
    have heq : (x₁, y₁) = (x₂, y₂) := a.coordinates.injective h
    exact congrArg (fun p : X.carrier × X.carrier =>
      (1 : ℂ) ⊗ₜ[ℝ] p.1 + Complex.I ⊗ₜ[ℝ] p.2) heq, by
    intro z
    obtain ⟨⟨x, y⟩, h⟩ := a.coordinates.surjective z
    exact ⟨_, (complexTensorMap_coordinates a x y).trans h⟩⟩

@[simp] theorem complexTensorEquiv_tmul (a : Complexification X Z) (z : ℂ) (x : X.carrier) :
    complexTensorEquiv a (z ⊗ₜ[ℝ] x) = z • a.j x := rfl

theorem complexTensorEquiv_intertwines (a : Complexification X Z) (b : Complexification Y W)
    (U : X.carrier →L[ℝ] Y.carrier) (T : Z.carrier →L[ℂ] W.carrier)
    (h : ∀ x, T (a.j x) = b.j (U x)) :
    T.toLinearMap.comp (complexTensorEquiv a).toLinearMap =
      (complexTensorEquiv b).toLinearMap.comp (LinearMap.baseChange ℂ U.toLinearMap) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro z x
  simp [h]

end Tensor

section Spectrum

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {S : Module.End ℂ E} {T : Module.End ℂ F}

private theorem inv_intertwines (e : E ≃ₗ[ℂ] F)
    (h : T.comp e.toLinearMap = e.toLinearMap.comp S) :
    S.comp e.symm.toLinearMap = e.symm.toLinearMap.comp T := by
  ext z
  apply e.injective
  have heq := DFunLike.congr_fun h (e.symm z)
  simpa using heq.symm

private def maxGenEigenspaceEquiv (e : E ≃ₗ[ℂ] F)
    (h : T.comp e.toLinearMap = e.toLinearMap.comp S) (z : ℂ) :
    Module.End.maxGenEigenspace S z ≃ₗ[ℂ] Module.End.maxGenEigenspace T z where
  toFun x := ⟨e x, Module.End.mapsTo_genEigenspace_of_comp e.toLinearMap h z ⊤ x.property⟩
  invFun y := ⟨e.symm y, Module.End.mapsTo_genEigenspace_of_comp e.symm.toLinearMap
    (inv_intertwines e h) z ⊤ y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (e.map_add x y)
  map_smul' c x := Subtype.ext (e.map_smul c x)

theorem eigenvaluesInLp_iff_of_intertwines (e : E ≃ₗ[ℂ] F)
    (h : T.comp e.toLinearMap = e.toLinearMap.comp S) (p : ℝ) :
    EigenvaluesInLp S p ↔ EigenvaluesInLp T p := by
  have hfin (z : ℂ) : Module.finrank ℂ (Module.End.maxGenEigenspace S z) =
      Module.finrank ℂ (Module.End.maxGenEigenspace T z) := (maxGenEigenspaceEquiv e h z).finrank_eq
  constructor
  · intro ⟨hS, hsum⟩
    refine ⟨fun z hz => ?_, by simpa only [hfin] using hsum⟩
    let := hS z hz
    exact (maxGenEigenspaceEquiv e h z).finiteDimensional
  · intro ⟨hT, hsum⟩
    refine ⟨fun z hz => ?_, by simpa only [hfin] using hsum⟩
    let := hT z hz
    exact (maxGenEigenspaceEquiv e h z).symm.finiteDimensional

end Spectrum

theorem realEigenvaluesInLp_iff_complexification {X : Space ℝ} {Z : Space ℂ}
    (a : Complexification X Z) (U : Operators ℝ X.carrier) (T : Operators ℂ Z.carrier)
    (h : ∀ x, T (a.j x) = a.j (U x)) (p : ℝ) :
    RealEigenvaluesInLp U p ↔ EigenvaluesInLp T.toLinearMap p :=
  eigenvaluesInLp_iff_of_intertwines (complexTensorEquiv a) (complexTensorEquiv_intertwines a a U T h) p

theorem realEigenvaluesInLp_iff_complexification_pow {X : Space ℝ} {Z : Space ℂ}
    (a : Complexification X Z) (U : Operators ℝ X.carrier) (T : Operators ℂ Z.carrier)
    (h : ∀ x, T (a.j x) = a.j (U x)) (n : ℕ) (p : ℝ) :
    RealEigenvaluesInLp (U ^ n) p ↔ EigenvaluesInLp (T ^ n).toLinearMap p := by
  apply realEigenvaluesInLp_iff_complexification a
  intro x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change T ((T ^ n) (a.j x)) = a.j (U ((U ^ n) x))
    rw [ih, h]

theorem complexifyOperator_mem_algebraicPower {X : Space ℝ} {Z : Space ℂ}
    (a : Complexification X Z) (r : ℕ) {U : Operators ℝ X.carrier}
    (hU : U ∈ AlgebraicPower IsNuclear r) : complexifyOperator a U ∈ AlgebraicPower IsNuclear r := by
  let R : Submodule ℂ (Operators ℂ Z.carrier) := AlgebraicPower IsNuclear r
  have hs : AlgebraicPower IsNuclear r ≤ (R.restrictScalars ℝ).comap (complexifyOperator a).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro S ⟨L, hL, hN, rfl⟩
    change complexifyOperator a L.prod ∈ R
    apply Submodule.subset_span
    refine ⟨L.map (complexifyOperator a), by simpa using hL, ?_, ?_⟩
    · intro T hT
      obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hT
      exact isNuclear_complexifyOperator a (hN V hV)
    · exact (map_list_prod (complexifyOperator a) L).symm
  exact hs hU

theorem realEigenvaluesInLp_of_lemma92 (h92 : ScalarPlusNuclear.Lemma92) {X : Space ℝ}
    (r : ℕ) (hr : 0 < r) {U : Operators ℝ X.carrier} (hU : U ∈ AlgebraicPower IsNuclear r) :
    RealEigenvaluesInLp U (2 / (r : ℝ)) := by
  obtain ⟨Z, ⟨a⟩⟩ := existsComplexification X
  exact (realEigenvaluesInLp_iff_complexification a U (complexifyOperator a U)
    (complexifyOperator_j a U) _).mpr (h92 Z.carrier r hr _ (complexifyOperator_mem_algebraicPower a r hU))

end ScalarPlusNuclear.Proofs
