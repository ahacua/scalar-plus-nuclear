import ScalarPlusNuclear.Families
import ScalarPlusNuclear.Proofs.Nuclear
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Module

noncomputable section

namespace ScalarPlusNuclear.Proofs

section Norm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem rotation_norm_le (x y : E) (t : ℝ) :
    ‖Real.cos t • x - Real.sin t • y‖ ≤ ‖x‖ + ‖y‖ := by
  calc
    _ ≤ ‖Real.cos t • x‖ + ‖Real.sin t • y‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖y‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact add_le_add
        (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t))
        (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t))

private theorem rotation_bdd (x y : E) :
    BddAbove (Set.range fun t : ℝ => ‖Real.cos t • x - Real.sin t • y‖) :=
  ⟨‖x‖ + ‖y‖, Set.forall_mem_range.mpr (rotation_norm_le x y)⟩

private theorem rotation_le (x y : E) (t : ℝ) :
    ‖Real.cos t • x - Real.sin t • y‖ ≤ complexificationNorm x y :=
  le_ciSup (rotation_bdd x y) t

private theorem complexificationNorm_le (x y : E) :
    complexificationNorm x y ≤ ‖x‖ + ‖y‖ :=
  ciSup_le (rotation_norm_le x y)

private theorem norm_left_le (x y : E) : ‖x‖ ≤ complexificationNorm x y := by
  simpa using rotation_le x y 0

private theorem norm_right_le (x y : E) : ‖y‖ ≤ complexificationNorm x y := by
  simpa using rotation_le x y (Real.pi / 2)

end Norm

section Coordinates

variable {X Y : Space ℝ} {Z W : Space ℂ}

private def coordinatesEquiv (a : Complexification X Z) :
    (X.carrier × X.carrier) ≃ₗ[ℝ] Z.carrier :=
  LinearEquiv.ofBijective
    { toFun p := a.j p.1 + Complex.I • a.j p.2
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, a.add, smul_add]
        abel
      map_smul' := by
        intro r p
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, a.real_smul,
          Complex.coe_smul, smul_add, smul_comm Complex.I r] }
    a.coordinates

private theorem coordinatesEquiv_apply (a : Complexification X Z) (p : X.carrier × X.carrier) :
    coordinatesEquiv a p = a.j p.1 + Complex.I • a.j p.2 := rfl

private theorem j_zero (a : Complexification X Z) : a.j 0 = 0 := by
  simpa using a.real_smul 0 0

private theorem norm_j (a : Complexification X Z) (x : X.carrier) : ‖a.j x‖ = ‖x‖ := by
  have hf := a.norm_formula x 0
  rw [j_zero, smul_zero, add_zero] at hf
  exact hf.trans (le_antisymm (by simpa using complexificationNorm_le x 0) (norm_left_le x 0))

private def realEmbedding (a : Complexification X Z) : X.carrier →L[ℝ] Z.carrier :=
  ({ toFun := a.j
     map_add' := a.add
     map_smul' := fun r x => a.real_smul r x } : X.carrier →ₗ[ℝ] Z.carrier).mkContinuous 1
    (by intro x; simp [norm_j a])

private def coordinates (a : Complexification X Z) :
    Z.carrier →L[ℝ] (X.carrier × X.carrier) :=
  (coordinatesEquiv a).symm.toLinearMap.mkContinuous 1 (by
    intro z
    let p := (coordinatesEquiv a).symm z
    have hz : z = a.j p.1 + Complex.I • a.j p.2 := by
      rw [← coordinatesEquiv_apply, LinearEquiv.apply_symm_apply]
    change ‖p‖ ≤ 1 * ‖z‖
    rw [one_mul, Prod.norm_def, hz, a.norm_formula]
    exact max_le (norm_left_le _ _) (norm_right_le _ _))

private theorem coordinates_spec (a : Complexification X Z) (z : Z.carrier) :
    a.j (coordinates a z).1 + Complex.I • a.j (coordinates a z).2 = z :=
  (coordinatesEquiv_apply a _).symm.trans ((coordinatesEquiv a).apply_symm_apply z)

private theorem coordinates_apply (a : Complexification X Z) (x y : X.carrier) :
    coordinates a (a.j x + Complex.I • a.j y) = (x, y) :=
  (coordinatesEquiv a).symm_apply_apply (x, y)

private theorem coordinates_j (a : Complexification X Z) (x : X.carrier) :
    coordinates a (a.j x) = (x, 0) := by
  simpa [j_zero] using coordinates_apply a x 0

private theorem coordinates_I (a : Complexification X Z) (z : Z.carrier) :
    coordinates a (Complex.I • z) = (-(coordinates a z).2, (coordinates a z).1) := by
  let p := coordinates a z
  have heq : Complex.I • z = a.j (-p.2) + Complex.I • a.j p.1 := by
    rw [← coordinates_spec a z, smul_add, smul_smul, Complex.I_mul_I]
    change Complex.I • a.j p.1 + (-1 : ℂ) • a.j p.2 = a.j (-p.2) + Complex.I • a.j p.1
    simp only [neg_one_smul, show a.j (-p.2) = -a.j p.2 from (realEmbedding a).map_neg p.2,
      add_comm]
  rw [heq, coordinates_apply]

private def extendRealMap (a : Complexification X Z) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (U : X.carrier →L[ℝ] F) : Z.carrier →L[ℂ] F := by
  let A := U.comp ((ContinuousLinearMap.fst ℝ _ _).comp (coordinates a))
  let B := U.comp ((ContinuousLinearMap.snd ℝ _ _).comp (coordinates a))
  let G := A + Complex.I • B
  have g_apply (z : Z.carrier) :
      G z = U (coordinates a z).1 + Complex.I • U (coordinates a z).2 := rfl
  have g_I (z : Z.carrier) : G (Complex.I • z) = Complex.I • G z := by
    rw [g_apply, g_apply, coordinates_I, smul_add, smul_smul, Complex.I_mul_I]
    simp [add_comm]
  exact
    { toFun := G
      map_add' := G.map_add
      map_smul' := by
        intro c z
        change G (c • z) = c • G z
        conv_lhs => rw [← Complex.re_add_im c]
        conv_rhs => rw [← Complex.re_add_im c]
        simp only [add_smul, mul_smul, Complex.coe_smul, G.map_add, G.map_smul, g_I]
      cont := G.continuous }

private theorem extendRealMap_apply (a : Complexification X Z) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (U : X.carrier →L[ℝ] F) (z : Z.carrier) :
    extendRealMap a U z = U (coordinates a z).1 + Complex.I • U (coordinates a z).2 := rfl

private theorem extendRealMap_j (a : Complexification X Z) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (U : X.carrier →L[ℝ] F) (x : X.carrier) :
    extendRealMap a U (a.j x) = U x := by
  rw [extendRealMap_apply, coordinates_j]
  simp

private theorem extendRealFunctional_norm_le (a : Complexification X Z) (f : Dual ℝ X.carrier) :
    ‖extendRealMap a (Complex.ofRealCLM.comp f)‖ ≤ 2 * ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let p := coordinates a z
  have hz : z = a.j p.1 + Complex.I • a.j p.2 := (coordinates_spec a z).symm
  have hp₁ : ‖p.1‖ ≤ ‖z‖ := (norm_left_le _ _).trans_eq ((a.norm_formula p.1 p.2).symm.trans (congrArg norm hz.symm))
  have hp₂ : ‖p.2‖ ≤ ‖z‖ := (norm_right_le _ _).trans_eq ((a.norm_formula p.1 p.2).symm.trans (congrArg norm hz.symm))
  rw [extendRealMap_apply]
  calc
    _ ≤ ‖f p.1‖ + ‖f p.2‖ := by
      simpa [p, norm_smul] using norm_add_le (↑(f p.1) : ℂ) (Complex.I • (↑(f p.2) : ℂ))
    _ ≤ ‖f‖ * ‖z‖ + ‖f‖ * ‖z‖ :=
      add_le_add ((f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hp₁ (norm_nonneg _)))
        ((f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hp₂ (norm_nonneg _)))
    _ = 2 * ‖f‖ * ‖z‖ := by ring

theorem realAndImaginaryParts : ScalarPlusNuclear.RealAndImaginaryParts := by
  intro X Y Z W a b T
  let S := (coordinates b).comp ((T.restrictScalars ℝ).comp (realEmbedding a))
  refine ⟨(ContinuousLinearMap.fst ℝ Y.carrier Y.carrier).comp S,
    (ContinuousLinearMap.snd ℝ Y.carrier Y.carrier).comp S, ?_⟩
  intro x
  exact (coordinates_spec b (T (a.j x))).symm

theorem nuclearComplexification : ScalarPlusNuclear.NuclearComplexification := by
  intro X Y Z W a b U hU
  obtain ⟨f, y, hs, hsum⟩ := hU
  let g n := extendRealMap a (Complex.ofRealCLM.comp (f n))
  let v n := b.j (y n)
  have hgv : Summable (fun n => ‖g n‖ * ‖v n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (f := fun n => 2 * (‖f n‖ * ‖y n‖)) _ (hs.mul_left 2)
    intro n
    rw [← mul_assoc, show ‖v n‖ = ‖y n‖ from norm_j b (y n)]
    exact mul_le_mul_of_nonneg_right (extendRealFunctional_norm_le a (f n)) (norm_nonneg _)
  let G n := (g n).smulRight (v n)
  have hG : Summable G := by
    apply Summable.of_norm
    simpa only [G, ContinuousLinearMap.norm_smulRight_apply] using hgv
  refine ⟨∑' n, G n, ⟨g, v, hgv, hG.hasSum⟩, ?_⟩
  intro x
  have hx := (ContinuousLinearMap.apply ℝ Y.carrier x).hasSum hsum
  have hz := (ContinuousLinearMap.apply ℂ W.carrier (a.j x)).hasSum hG.hasSum
  have hy := (realEmbedding b).hasSum hx
  change HasSum _ (b.j (U x)) at hy
  apply HasSum.unique hz
  convert hy using 1
  ext n
  change g n (a.j x) • b.j (y n) = b.j (f n x • y n)
  simp only [g, extendRealMap_j, b.real_smul]
  rfl

private theorem complexMap_ext (a : Complexification X Z) {S T : Z.carrier →L[ℂ] W.carrier}
    (h : ∀ x, S (a.j x) = T (a.j x)) : S = T := by
  ext z
  obtain ⟨⟨x, y⟩, rfl⟩ := a.coordinates.surjective z
  simp [h]

/-- Scalar extension of operators to a fixed complexification. -/
def complexifyOperator (a : Complexification X Z) :
    (X.carrier →L[ℝ] X.carrier) →ₐ[ℝ] (Z.carrier →L[ℂ] Z.carrier) where
  toFun T := extendRealMap a ((realEmbedding a).comp T)
  map_one' := complexMap_ext a (fun x => by rw [extendRealMap_j]; rfl)
  map_mul' T U := complexMap_ext a fun x => by
    rw [mul_apply_eq_comp, extendRealMap_j, extendRealMap_j]
    exact (extendRealMap_j a ((realEmbedding a).comp T) (U x)).symm
  map_zero' := complexMap_ext a fun x => by
    rw [extendRealMap_j]
    change a.j 0 = 0
    exact j_zero a
  map_add' T U := complexMap_ext a fun x => by
    rw [add_apply, extendRealMap_j, extendRealMap_j, extendRealMap_j]
    exact a.add (T x) (U x)
  commutes' r := complexMap_ext a fun x => by
    simp only [Algebra.algebraMap_eq_smul_one, extendRealMap_j]
    exact a.real_smul r x

@[simp] theorem complexifyOperator_j (a : Complexification X Z)
    (T : X.carrier →L[ℝ] X.carrier) (x : X.carrier) : complexifyOperator a T (a.j x) = a.j (T x) :=
  extendRealMap_j a _ x

theorem isNuclear_complexifyOperator (a : Complexification X Z)
    {T : X.carrier →L[ℝ] X.carrier} (hT : IsNuclear T) : IsNuclear (complexifyOperator a T) := by
  obtain ⟨U, hU, hj⟩ := nuclearComplexification X X Z Z a a T hT
  have heq : U = complexifyOperator a T := complexMap_ext a fun x => (hj x).trans (complexifyOperator_j a T x).symm
  exact heq ▸ hU

theorem allNuclear_complexification (a : Complexification X Z) (b : Complexification Y W)
    (h : ∀ S : X.carrier →L[ℝ] Y.carrier, IsNuclear S) (T : Z.carrier →L[ℂ] W.carrier) :
    IsNuclear T := by
  obtain ⟨U, V, huv⟩ := realAndImaginaryParts X Y Z W a b T
  obtain ⟨S, hS, hSU⟩ := nuclearComplexification X Y Z W a b U (h U)
  obtain ⟨R, hR, hRV⟩ := nuclearComplexification X Y Z W a b V (h V)
  have heq : T = S + Complex.I • R := complexMap_ext a fun x => by
    simpa [hSU, hRV] using huv x
  rw [heq]
  exact isNuclear_add hS (isNuclear_smul _ hR)

private theorem scalarPlusNuclear_complexification (a : Complexification X Z)
    (h : HasScalarPlusNuclearProperty ℝ X.carrier) :
    HasScalarPlusNuclearProperty ℂ Z.carrier := by
  intro T
  obtain ⟨U, V, huv⟩ := realAndImaginaryParts X X Z Z a a T
  obtain ⟨u, hU⟩ := h U
  obtain ⟨v, hV⟩ := h V
  obtain ⟨S, hS, hSU⟩ := nuclearComplexification X X Z Z a a _ hU
  obtain ⟨R, hR, hRV⟩ := nuclearComplexification X X Z Z a a _ hV
  refine ⟨(u : ℂ) + Complex.I * (v : ℂ), ?_⟩
  have heq : T - ((u : ℂ) + Complex.I * (v : ℂ)) • ContinuousLinearMap.id ℂ Z.carrier =
      S + Complex.I • R := complexMap_ext a fun x => by
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, add_apply, huv, hSU, hRV,
      add_smul, mul_smul]
    have hsub (p q : X.carrier) : a.j (p - q) = a.j p - a.j q := (realEmbedding a).map_sub _ _
    rw [hsub, hsub, a.real_smul, a.real_smul, smul_sub]
    abel
  rw [heq]
  exact isNuclear_add hS (isNuclear_smul _ hR)

end Coordinates

section Existence

private def Complexified (E : Type) := E × E

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private instance : AddCommGroup (Complexified E) := inferInstanceAs (AddCommGroup (E × E))

private def complexSmul (c : ℂ) (p : E × E) : E × E :=
  (c.re • p.1 - c.im • p.2, c.im • p.1 + c.re • p.2)

private instance : Module ℂ (Complexified E) where
  smul := complexSmul
  one_smul p := by
    change complexSmul 1 p = p
    simpa [complexSmul] using (Prod.eta (p : E × E))
  zero_smul p := by change complexSmul 0 p = (0, 0); simp [complexSmul]
  smul_zero c := by change complexSmul c (0, 0) = (0, 0); simp [complexSmul]
  mul_smul c d p := by
    change complexSmul (c * d) p = complexSmul c (complexSmul d p)
    apply Prod.ext <;> simp only [complexSmul, Complex.mul_re, Complex.mul_im] <;> module
  smul_add c p q := by
    change complexSmul c (p.1 + q.1, p.2 + q.2) =
      ((complexSmul c p).1 + (complexSmul c q).1, (complexSmul c p).2 + (complexSmul c q).2)
    apply Prod.ext <;> simp only [complexSmul] <;> module
  add_smul c d p := by
    change complexSmul (c + d) p =
      ((complexSmul c p).1 + (complexSmul d p).1, (complexSmul c p).2 + (complexSmul d p).2)
    apply Prod.ext <;> simp only [complexSmul, Complex.add_re, Complex.add_im] <;> module

private instance : Norm (Complexified E) :=
  ⟨fun p => complexificationNorm p.1 p.2⟩

private theorem rotation_complex_smul (c : ℂ) (p : E × E) (t : ℝ) :
    ‖Real.cos t • (complexSmul c p).1 - Real.sin t • (complexSmul c p).2‖ =
      ‖c‖ * ‖Real.cos (t + c.arg) • p.1 - Real.sin (t + c.arg) • p.2‖ := by
  rw [← Real.norm_of_nonneg (norm_nonneg c), ← norm_smul]
  congr 1
  simp only [complexSmul, Real.cos_add, Real.sin_add]
  nth_rw 1 [← Complex.norm_mul_cos_arg c, ← Complex.norm_mul_sin_arg c]
  rw [← Complex.norm_mul_cos_arg c, ← Complex.norm_mul_sin_arg c]
  module

private theorem complexificationNorm_complex_smul (c : ℂ) (p : E × E) :
    complexificationNorm (complexSmul c p).1 (complexSmul c p).2 =
      ‖c‖ * complexificationNorm p.1 p.2 := by
  apply le_antisymm
  · apply ciSup_le
    intro t
    rw [rotation_complex_smul]
    exact mul_le_mul_of_nonneg_left (rotation_le p.1 p.2 _) (norm_nonneg _)
  · by_cases h : c = 0
    · simp only [h, norm_zero, zero_mul]
      exact (norm_nonneg (complexSmul (0 : ℂ) p).1).trans (norm_left_le _ _)
    · rw [mul_comm, ← le_div_iff₀ (norm_pos_iff.mpr h)]
      apply ciSup_le
      intro t
      rw [le_div_iff₀ (norm_pos_iff.mpr h), mul_comm]
      have ht := rotation_le (complexSmul c p).1 (complexSmul c p).2 (t - c.arg)
      rwa [rotation_complex_smul, sub_add_cancel] at ht

private theorem complexifiedCore : NormedSpace.Core ℂ (Complexified E) where
  norm_nonneg p := (norm_nonneg _).trans (norm_left_le p.1 p.2)
  norm_smul c p := complexificationNorm_complex_smul c p
  norm_triangle p q := by
    apply ciSup_le
    intro t
    change ‖Real.cos t • (p.1 + q.1) - Real.sin t • (p.2 + q.2)‖ ≤ _
    rw [smul_add, smul_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (rotation_le _ _ _) (rotation_le _ _ _))
  norm_eq_zero_iff p := by
    constructor
    · intro hp
      have h₁ : ‖p.1‖ = 0 := le_antisymm (hp ▸ norm_left_le p.1 p.2) (norm_nonneg _)
      have h₂ : ‖p.2‖ = 0 := le_antisymm (hp ▸ norm_right_le p.1 p.2) (norm_nonneg _)
      exact Prod.ext (norm_eq_zero.mp h₁) (norm_eq_zero.mp h₂)
    · rintro rfl
      change complexificationNorm (0 : E) 0 = 0
      exact le_antisymm (by simpa using complexificationNorm_le (0 : E) 0)
        ((norm_nonneg (0 : E)).trans (norm_left_le 0 0))

private instance : NormedAddCommGroup (Complexified E) :=
  NormedAddCommGroup.ofCore complexifiedCore

private instance : NormedSpace ℂ (Complexified E) := NormedSpace.ofCore complexifiedCore

private def complexifiedUniformEquiv : Complexified E ≃ᵤ (E × E) where
  toFun p := p
  invFun p := p
  left_inv _ := rfl
  right_inv _ := rfl
  uniformContinuous_toFun := by
    apply LipschitzWith.uniformContinuous (K := 1)
    apply lipschitzWith_iff_dist_le_mul.2
    intro p q
    have h₁ := @dist_eq_norm_sub (E × E) _ p q
    have h₂ := @dist_eq_norm_sub (Complexified E) _ p q
    change @dist (E × E) _ p q ≤ 1 * @dist (Complexified E) _ p q
    rw [h₁, h₂, one_mul]
    exact max_le (norm_left_le _ _) (norm_right_le _ _)
  uniformContinuous_invFun := by
    apply LipschitzWith.uniformContinuous (K := 2)
    apply lipschitzWith_iff_dist_le_mul.2
    intro p q
    have h₁ := le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖
    have h₂ := le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖
    have hprod := @dist_eq_norm_sub (E × E) _ p q
    have hnew := @dist_eq_norm_sub (Complexified E) _ p q
    change @dist (Complexified E) _ p q ≤ 2 * @dist (E × E) _ p q
    rw [hnew, hprod]
    change complexificationNorm (p.1 - q.1) (p.2 - q.2) ≤ 2 * ‖p - q‖
    exact (complexificationNorm_le _ _).trans (by rw [Prod.norm_def]; dsimp; linarith)

private instance [CompleteSpace E] : CompleteSpace (Complexified E) :=
  complexifiedUniformEquiv.completeSpace_iff.mpr inferInstance

theorem existsComplexification : ScalarPlusNuclear.ExistsComplexification := by
  intro X
  let Z : Space ℂ := { carrier := Complexified X.carrier }
  refine ⟨Z, ⟨{
    j := fun x => (x, 0)
    add := ?_
    real_smul := ?_
    coordinates := ?_
    norm_formula := ?_ }⟩⟩
  · intro x y
    change (x + y, (0 : X.carrier)) = (x + y, 0 + 0)
    simp
  · intro r x
    change (r • x, (0 : X.carrier)) = complexSmul (r : ℂ) (x, 0)
    simp [complexSmul]
  · have hcoord (p : X.carrier × X.carrier) :
        (show Z.carrier from (p.1, 0)) + Complex.I • (show Z.carrier from (p.2, 0)) = p := by
      change (p.1 + (complexSmul Complex.I (p.2, 0)).1,
        0 + (complexSmul Complex.I (p.2, 0)).2) = p
      simp [complexSmul]
    exact ⟨fun p q hpq => (hcoord p).symm.trans (hpq.trans (hcoord q)), fun p => ⟨p, hcoord p⟩⟩
  · intro x y
    change complexificationNorm ((x, 0) + complexSmul Complex.I (y, 0)).1
      ((x, 0) + complexSmul Complex.I (y, 0)).2 = _
    simp [complexSmul]

end Existence

section Transfer

open Filter Topology

private theorem cotypeTwo_of_split {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (h : HasCotypeTwo ℝ E) (P Q : F →L[ℝ] E)
    {A : ℝ} (hA : 0 < A) (hPQ : ∀ x, ‖x‖ ≤ A * (‖P x‖ + ‖Q x‖)) :
    HasCotypeTwo ℝ F := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨2 * A * (C * (‖P‖ + ‖Q‖ + 1)), by positivity, ?_⟩
  intro d x
  let sx (s : Fin d → Bool) := ∑ i, (if s i then (1 : ℝ) else -1) • x i
  let avg := (∑ s, ‖sx s‖) / (2 : ℝ) ^ d
  let lp := ∑ i, ‖P (x i)‖ ^ 2
  let lq := ∑ i, ‖Q (x i)‖ ^ 2
  have hp0 : 0 ≤ lp := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq0 : 0 ≤ lq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have havg : 0 ≤ avg := by dsimp [avg]; positivity
  have bound (R : F →L[ℝ] E) :
      Real.sqrt (∑ i, ‖R (x i)‖ ^ 2) ≤ C * (‖R‖ * avg) := by
    refine (hc d (fun i => R (x i))).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    change (∑ s : Fin d → Bool, ‖∑ i, (if s i then (1 : ℝ) else -1) • R (x i)‖) /
      (2 : ℝ) ^ d ≤ ‖R‖ * ((∑ s, ‖sx s‖) / (2 : ℝ) ^ d)
    rw [← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => ?_) (by positivity)
    convert R.le_opNorm (sx s) using 1
    simp only [sx, map_sum, map_smul]
  have hsquare : (∑ i, ‖x i‖ ^ 2) ≤ (2 * A) ^ 2 * (lp + lq) := by
    simp only [lp, lq, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      ‖x i‖ ^ 2 ≤ (A * (‖P (x i)‖ + ‖Q (x i)‖)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hPQ (x i))
      _ = A ^ 2 * (‖P (x i)‖ + ‖Q (x i)‖) ^ 2 := by ring
      _ ≤ A ^ 2 * (4 * (‖P (x i)‖ ^ 2 + ‖Q (x i)‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg A)
        nlinarith [sq_nonneg (‖P (x i)‖ - ‖Q (x i)‖), sq_nonneg ‖P (x i)‖, sq_nonneg ‖Q (x i)‖]
      _ = _ := by ring
  have hsqrt : Real.sqrt (lp + lq) ≤ Real.sqrt lp + Real.sqrt lq := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    nlinarith [Real.sq_sqrt (add_nonneg hp0 hq0), Real.sq_sqrt hp0, Real.sq_sqrt hq0,
      mul_nonneg (Real.sqrt_nonneg lp) (Real.sqrt_nonneg lq)]
  change Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ _ * avg
  calc
    _ ≤ Real.sqrt ((2 * A) ^ 2 * (lp + lq)) := Real.sqrt_le_sqrt hsquare
    _ = 2 * A * Real.sqrt (lp + lq) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ 2 * A * (Real.sqrt lp + Real.sqrt lq) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ ≤ 2 * A * (C * (‖P‖ * avg) + C * (‖Q‖ * avg)) :=
      mul_le_mul_of_nonneg_left (add_le_add (bound P) (bound Q)) (by positivity)
    _ ≤ _ := by
      have hnonneg := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * A) hC.le) havg
      nlinarith

private theorem cotypeTwo_complex {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (h : HasCotypeTwo ℝ F) : HasCotypeTwo ℂ F := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C, hC, fun d x => ?_⟩
  have hsign (s : Fin d → Bool) (i : Fin d) :
      (if s i then (1 : ℂ) else -1) • x i = (if s i then (1 : ℝ) else -1) • x i := by
    split <;> simp
  simpa only [hsign] using hc d x

private def assembled {X : Space ℝ} {Z : Space ℂ} (a : Complexification X Z) :
    (X.carrier × X.carrier) →L[ℝ] Z.carrier :=
  (coordinatesEquiv a).toLinearMap.mkContinuous 2 fun p => by
    change ‖a.j p.1 + Complex.I • a.j p.2‖ ≤ 2 * ‖p‖
    rw [a.norm_formula]
    exact (complexificationNorm_le _ _).trans (by
      rw [Prod.norm_def]
      linarith [le_max_left ‖p.1‖ ‖p.2‖, le_max_right ‖p.1‖ ‖p.2‖])

private theorem complexification_schur {X : Space ℝ} {Z : Space ℂ} (a : Complexification X Z)
    (h : HasSchurProperty ℝ X.carrier) : HasSchurProperty ℂ Z.carrier := by
  intro z w hw
  have h₁ (f : Dual ℝ X.carrier) :
      Tendsto (fun n => f (coordinates a (z n)).1) atTop (𝓝 (f (coordinates a w).1)) := by
    let g := extendRealMap a (Complex.ofRealCLM.comp f)
    have hg (u : Z.carrier) : (g u).re = f (coordinates a u).1 := by
      simp [g, extendRealMap_apply, smul_eq_mul]
    simpa only [Function.comp_def, hg] using (Complex.continuous_re.tendsto (g w)).comp (hw g)
  have h₂ (f : Dual ℝ X.carrier) :
      Tendsto (fun n => f (coordinates a (z n)).2) atTop (𝓝 (f (coordinates a w).2)) := by
    let g := extendRealMap a (Complex.ofRealCLM.comp f)
    have hg (u : Z.carrier) : (g u).im = f (coordinates a u).2 := by
      simp [g, extendRealMap_apply, smul_eq_mul]
    simpa only [Function.comp_def, hg] using (Complex.continuous_im.tendsto (g w)).comp (hw g)
  have hcoords := (h _ _ h₁).prodMk_nhds (h _ _ h₂)
  have hass (u : Z.carrier) : assembled a ((coordinates a u).1, (coordinates a u).2) = u :=
    coordinates_spec a u
  simpa only [Function.comp_def, hass] using
    ((assembled a).continuous.tendsto _).comp hcoords

private def dualComponent {X : Space ℝ} {Z : Space ℂ} (a : Complexification X Z)
    (R : ℂ →L[ℝ] ℝ) : Dual ℂ Z.carrier →L[ℝ] Dual ℝ X.carrier :=
  (ContinuousLinearMap.compL ℝ _ _ _ R).comp
    (((ContinuousLinearMap.compL ℝ _ _ _).flip (realEmbedding a)).comp
      (ContinuousLinearMap.restrictScalarsIsometry ℂ Z.carrier ℂ ℝ ℝ).toContinuousLinearMap)

private theorem dualComponent_apply {X : Space ℝ} {Z : Space ℂ} (a : Complexification X Z)
    (R : ℂ →L[ℝ] ℝ) (f : Dual ℂ Z.carrier) (x : X.carrier) :
    dualComponent a R f x = R (f (a.j x)) := rfl

private theorem complexification_cotype_dual {X : Space ℝ} {Z : Space ℂ} (a : Complexification X Z)
    (h : HasCotypeTwo ℝ (Dual ℝ X.carrier)) : HasCotypeTwo ℂ (Dual ℂ Z.carrier) := by
  apply cotypeTwo_complex
  refine cotypeTwo_of_split h (dualComponent a Complex.reCLM) (dualComponent a Complex.imCLM)
    (A := 2) (by norm_num) fun f => ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let p := coordinates a z
  have hz := coordinates_spec a z
  have hp₁ : ‖p.1‖ ≤ ‖z‖ := by rw [← hz, a.norm_formula]; exact norm_left_le _ _
  have hp₂ : ‖p.2‖ ≤ ‖z‖ := by rw [← hz, a.norm_formula]; exact norm_right_le _ _
  let P := dualComponent a Complex.reCLM f
  let Q := dualComponent a Complex.imCLM f
  have hmeasure (x : X.carrier) : ‖f (a.j x)‖ ≤ (‖P‖ + ‖Q‖) * ‖x‖ := by
    calc
      _ = ‖(P x : ℂ) + (Q x : ℂ) * Complex.I‖ := by
        simp [P, Q, dualComponent_apply, Complex.re_add_im]
      _ ≤ ‖P x‖ + ‖Q x‖ := by simpa [norm_mul] using norm_add_le (P x : ℂ) ((Q x : ℂ) * Complex.I)
      _ ≤ _ := by rw [add_mul]; exact add_le_add (P.le_opNorm _) (Q.le_opNorm _)
  calc
    ‖f z‖ = ‖f (a.j p.1) + Complex.I • f (a.j p.2)‖ := by
      rw [← map_smul, ← map_add, show a.j p.1 + Complex.I • a.j p.2 = z from hz]
    _ ≤ ‖f (a.j p.1)‖ + ‖f (a.j p.2)‖ := by simpa [norm_smul] using norm_add_le (f (a.j p.1)) (Complex.I • f (a.j p.2))
    _ ≤ (‖P‖ + ‖Q‖) * ‖z‖ + (‖P‖ + ‖Q‖) * ‖z‖ :=
      add_le_add ((hmeasure _).trans (mul_le_mul_of_nonneg_left hp₁ (by positivity)))
        ((hmeasure _).trans (mul_le_mul_of_nonneg_left hp₂ (by positivity)))
    _ = 2 * (‖P‖ + ‖Q‖) * ‖z‖ := by ring

theorem passageToComplexScalars : ScalarPlusNuclear.PassageToComplexScalars := by
  intro X Z ⟨a⟩ ⟨hinf, hsep, hschur, hscalar, hcotype, hcotypedual⟩
  refine ⟨?_, ?_, complexification_schur a hschur, scalarPlusNuclear_complexification a hscalar,
    ?_, complexification_cotype_dual a hcotypedual⟩
  · intro hz
    let : FiniteDimensional ℂ Z.carrier := hz
    let : FiniteDimensional ℝ Z.carrier := FiniteDimensional.trans ℝ ℂ Z.carrier
    apply hinf
    exact FiniteDimensional.of_injective (realEmbedding a).toLinearMap fun x y hxy => by
      have heq : a.j x = a.j y := hxy
      have hcoord := congrArg (coordinates a) heq
      rw [coordinates_j, coordinates_j] at hcoord
      exact congrArg Prod.fst hcoord
  · let : TopologicalSpace.SeparableSpace X.carrier := hsep
    have hsurj : Function.Surjective (assembled a) := a.coordinates.surjective
    exact hsurj.denseRange.separableSpace (assembled a).continuous
  · apply cotypeTwo_complex
    refine cotypeTwo_of_split hcotype ((ContinuousLinearMap.fst ℝ _ _).comp (coordinates a))
      ((ContinuousLinearMap.snd ℝ _ _).comp (coordinates a)) (A := 1) (by norm_num) fun z => ?_
    change ‖z‖ ≤ 1 * (‖(coordinates a z).1‖ + ‖(coordinates a z).2‖)
    have hn : ‖z‖ = complexificationNorm (coordinates a z).1 (coordinates a z).2 :=
      (congrArg norm (coordinates_spec a z).symm).trans (a.norm_formula _ _)
    rw [one_mul, hn]
    exact complexificationNorm_le _ _

end Transfer

theorem theorem11Complex_of_real (h : ScalarPlusNuclear.Theorem11 ℝ) :
    ScalarPlusNuclear.Theorem11 ℂ := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨Z, ha⟩ := existsComplexification X
  exact ⟨Z, passageToComplexScalars X Z ha hX⟩

theorem theorem12Complex_of_real (h : ScalarPlusNuclear.Theorem12 ℝ) :
    ScalarPlusNuclear.Theorem12 ℂ := by
  obtain ⟨X, hX, hN⟩ := h
  choose Z hZ using fun α => existsComplexification (X α)
  let a (α : Branch) : Complexification (X α) (Z α) := Classical.choice (hZ α)
  refine ⟨Z, fun α => passageToComplexScalars _ _ (hZ α) (hX α), ?_⟩
  intro α β hab
  exact allNuclear_complexification (a α) (a β) (hN α β hab)

end ScalarPlusNuclear.Proofs
