import ScalarPlusNuclear.Proofs.Blocks

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Descend a bounded linear formula through the sum map to its range. -/
theorem assemble_operator_on_sum {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    {P Q : Submodule ℝ X} (C : Z →ₗ[ℝ] X) (hQ : Q = P ⊔ LinearMap.range C)
    (f : P →ₗ[ℝ] Y) (p : Z →ₗ[ℝ] Y) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (x : P) z, ‖f x + p z‖ ≤ B * ‖x.val + C z‖) :
    ∃ F : Q →L[ℝ] Y, ‖F‖ ≤ B ∧
      ∀ (x : P) z (hxz : x.val + C z ∈ Q), F ⟨x.val + C z,hxz⟩ = f x + p z := by
  let S : P × Z →ₗ[ℝ] X := P.subtype.coprod C
  have hmem (xz : P × Z) : S xz ∈ Q := by
    rw [hQ, Submodule.mem_sup]
    exact ⟨xz.1.val, xz.1.prop, C xz.2, ⟨xz.2,rfl⟩, rfl⟩
  let L := S.codRestrict Q hmem
  have hsurj : Function.Surjective L := by
    intro y
    have hy : y.val ∈ P ⊔ LinearMap.range C := hQ.le y.prop
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨x, hx, _, ⟨z,rfl⟩, heq⟩
    exact ⟨(⟨x,hx⟩,z), Subtype.ext heq⟩
  let G := f.coprod p
  have hG (xz : P × Z) : ‖G xz‖ ≤ B * ‖L xz‖ := hbound xz.1 xz.2
  have hker : LinearMap.ker L ≤ LinearMap.ker G := by
    intro x hx
    have hk := hG x
    rw [LinearMap.mem_ker.mp hx, norm_zero, mul_zero] at hk
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp hk)
  let K := (LinearMap.ker L).liftQ G hker
  let M := K.comp (L.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hM (xz : P × Z) : M (L xz) = G xz := by simp [M, K]
  have hMbound (y : Q) : ‖M y‖ ≤ B * ‖y‖ := by
    obtain ⟨xz,rfl⟩ := hsurj y
    simpa only [hM] using hG xz
  exact ⟨M.mkContinuous B hMbound, M.mkContinuous_norm_le hB hMbound,
    fun x z _ => hM (x,z)⟩

/-- Glue bounded pieces across the normalized quotient relation. -/
theorem glue_quotient_operator {d : ℕ} {b : ACBlock d} {η : ℝ}
    {P Q : Submodule ℝ X} {D : Hilb ℝ d →L[ℝ] X}
    (C : Coordinates b.N →ₗ[ℝ] X) (hQ : Q = P ⊔ LinearMap.range C)
    (hD : ∀ h, D h ∈ P) (hC : ∀ v ∈ b.V, C v = η • D (b.adjoint v))
    (hn : ∀ x ∈ P, ∀ y, ‖x + C y‖ =
      ⨅ v : b.V, ‖x - η • D (b.adjoint v.val)‖ + meanL1 (y + v.val))
    (A : P →L[ℝ] Y) (p : Coordinates b.N →ₗ[ℝ] Y) {B : ℝ}
    (hA : ‖A‖ ≤ B) (hp : ∀ y, ‖p y‖ ≤ B * meanL1 y)
    (hglue : ∀ (v : b.V) (hv : C v.val ∈ P), p v.val = A ⟨C v.val,hv⟩) :
    ∃ F : Q →L[ℝ] Y, ‖F‖ ≤ B ∧
      ∀ (x : P) y (hxy : x.val + C y ∈ Q), F ⟨x.val + C y,hxy⟩ = A x + p y := by
  have hB := (norm_nonneg A).trans hA
  refine assemble_operator_on_sum C hQ A.toLinearMap p hB fun x y => ?_
  change ‖A x + p y‖ ≤ _
  rcases hB.eq_or_lt with hz | hpos
  · have h0 : ‖A x‖ ≤ 0 := by simpa only [← hz, zero_mul] using A.le_of_opNorm_le hA x
    have h1 : ‖p y‖ ≤ 0 := by simpa only [← hz, zero_mul] using hp y
    rw [← hz, zero_mul]
    exact (norm_add_le _ _).trans (by linarith)
  rw [mul_comm B]
  apply (div_le_iff₀ hpos).1
  rw [hn x.val x.prop]
  apply le_ciInf
  intro v
  have hv : C v.val ∈ P := by rw [hC _ v.prop]; exact P.smul_mem _ (hD _)
  rw [← hC _ v.prop]
  apply (div_le_iff₀ hpos).2
  let w : P := ⟨C v.val,hv⟩
  have hsum : A x + p y = A (x - w) + p (y + v.val) := by
    rw [map_sub, map_add, hglue v hv]
    change A x + _ = A x - A w + (_ + A w)
    abel
  rw [hsum, mul_comm _ B, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (A.le_of_opNorm_le hA (x - w)) (hp _))

end ScalarPlusNuclear.Proofs
