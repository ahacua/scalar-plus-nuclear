import ScalarPlusNuclear.Proofs.Lifting
import ScalarPlusNuclear.Proofs.QuotientOperator

noncomputable section

open scoped InnerProductSpace BigOperators

namespace ScalarPlusNuclear.Proofs

def meanPairLeft {N : ℕ} (y : Coordinates N) : Coordinates N →ₗ[ℝ] ℝ where
  toFun := fun x => meanPair x y
  map_add' x z := meanPair_add x z y
  map_smul' a x := by
    simp only [meanPair, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, mul_div_assoc]

theorem meanL1_single_one {N : ℕ} (i : Fin N) :
    meanL1 (Pi.single i (1 : ℝ) : Coordinates N) = 1 / N := by
  simp [meanL1, Pi.single_apply, apply_ite abs]

theorem abs_meanPair_le {N : ℕ} (x y : Coordinates N) :
    |meanPair x y| ≤ meanL1 x * ‖y‖ := by
  unfold meanPair meanL1
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i) (abs_nonneg _)

theorem eq_of_meanPair_eq {N : ℕ} (hN : 0 < N) {x z : Coordinates N}
    (h : ∀ y, meanPair y x = meanPair y z) : x = z := by
  apply sub_eq_zero.mp
  apply coord_eq_zero_of_meanPair_eq_zero hN
  have hs := h (x - z)
  rw [meanPair_swap, show meanPair (x - z) (x - z) =
    meanPairLeft (x - z) (x - z) from rfl, map_sub]
  change meanPair x (x - z) - meanPair z (x - z) = _
  rw [meanPair_swap x (x - z), meanPair_swap z (x - z), hs, sub_self]

theorem block_mem_R_of_orthogonal_V {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (x : Coordinates b.N)
    (hx : ∀ v ∈ b.V, meanPair v x = 0) : x ∈ b.R := by
  have hx' : x ∈ b.V ⊔ b.R := by rw [hb.2.1]; exact Submodule.mem_top
  obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
  have h := hx v hv
  rw [meanPair_swap v (v + z), meanPair_add, meanPair_swap z v,
    block_orthogonal_V_R b hb hv hz, add_zero] at h
  simpa only [coord_eq_zero_of_meanPair_eq_zero b.positive h, zero_add] using hz

def meanPairTranspose {M N : ℕ} (A : Coordinates M →ₗ[ℝ] Coordinates N) :
    Coordinates N →ₗ[ℝ] Coordinates M :=
  LinearMap.pi fun i => (M : ℝ) • meanPairLeft (A (Pi.single i 1))

theorem meanPairTranspose_pairing {M N : ℕ} (hM : 0 < M)
    (A : Coordinates M →ₗ[ℝ] Coordinates N) (x : Coordinates M) (y : Coordinates N) :
    meanPair x (meanPairTranspose A y) = meanPair (A x) y := by
  let Λ := (meanPairLeft y).comp A
  have h := congrArg Λ (coord_sum_single x)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change (∑ i, x i * meanPair (A (Pi.single i 1)) y) = meanPair (A x) y at h
  rw [← h, meanPair, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  change x i * ((M : ℝ) * meanPair y (A (Pi.single i 1))) / M = _
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [meanPair_swap y]
  field_simp

theorem meanPairTranspose_bound {M N : ℕ} (hM : 0 < M)
    (A : Coordinates M →ₗ[ℝ] Coordinates N) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x, ‖A x‖ ≤ C * meanL1 x) (y : Coordinates N) :
    ‖meanPairTranspose A y‖ ≤ C * meanL1 y := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (meanL1_nonneg y))).2
  intro i
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  change |(M : ℝ) * meanPair y (A (Pi.single i 1))| ≤ _
  rw [abs_mul, abs_of_pos hM']
  calc
    _ ≤ (M : ℝ) * (meanL1 y * ‖A (Pi.single i 1)‖) :=
      mul_le_mul_of_nonneg_left (abs_meanPair_le _ _) hM'.le
    _ ≤ (M : ℝ) * (meanL1 y * (C * (1 / (M : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (meanL1_nonneg _)) hM'.le
      simpa only [meanL1_single_one] using hA (Pi.single i 1)
    _ = _ := by field_simp

theorem block_adjoint_zero_on_R {d : ℕ} (b : ACBlock d) {κ : ℝ} (hb : b.admissible κ)
    {x : Coordinates b.N} (hx : x ∈ b.R) : b.adjoint x = 0 := by
  have h := hb.2.2.2.1 (b.I (b.adjoint x)) (LinearMap.mem_range_self _ _) x hx
  rw [← inner_adjoint, real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem meanPair_S_V_eq_inner_adjoint {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {y z : Coordinates b.N} (hy : y ∈ b.S) (hz : z ∈ b.V) :
    meanPair y z = ⟪b.adjoint y, b.adjoint z⟫_ℝ := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨h,rfl⟩ := hu
  have hA : b.adjoint (b.I h + v) = h := by
    change blockAdjointLinear b (b.I h + v) = h
    rw [map_add]
    change b.adjoint (b.I h) + b.adjoint v = h
    rw [block_adjoint_is_leftInverse b hb, block_adjoint_zero_on_R b hb hv, add_zero]
  rw [hA, meanPair_add, meanPair_swap v z, block_orthogonal_V_R b hb hz hv,
    add_zero, inner_adjoint]

private theorem transpose_inner_map {d N : ℕ} (b : ACBlock d) (T : Coordinates N →ₗ[ℝ] Hilb ℝ d)
    (hN : 0 < N) (hT : ∀ x, ‖T x‖ ≤ meanL1 x) {κ : ℝ} (hκ : 0 < κ)
    (hb : b.admissible κ) :
    ∃ p : b.S →ₗ[ℝ] Coordinates N,
      (∀ y x, meanPair x (p y) = ⟪b.adjoint y.val, T x⟫_ℝ) ∧
      ∀ y, ‖p y‖ ≤ κ⁻¹ * meanL1 y.val := by
  let P := LinearMap.pi fun i : Fin N =>
    (N : ℝ) • (innerSL ℝ (T (Pi.single i 1))).toLinearMap
  let p := P.comp ((blockAdjointLinear b).comp b.S.subtype)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨p, ?_, ?_⟩
  · intro y x
    let Λ := (innerSL ℝ (b.adjoint y.val)).toLinearMap.comp T
    have h := congrArg Λ (coord_sum_single x)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ i, x i * ⟪b.adjoint y.val, T (Pi.single i 1)⟫_ℝ) =
      ⟪b.adjoint y.val, T x⟫_ℝ at h
    rw [← h, meanPair, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change x i * ((N : ℝ) * ⟪T (Pi.single i 1), b.adjoint y.val⟫_ℝ) / N = _
    rw [real_inner_comm (T (Pi.single i 1))]
    field_simp
  · intro y
    have hy : ‖b.adjoint y.val‖ ≤ κ⁻¹ * meanL1 y.val := by
      rw [← div_eq_inv_mul]
      apply (adjoint_le_sqrt_meanPair b hb y.val).trans
      apply (le_div_iff₀ hκ).2
      rw [mul_comm]
      exact hb.2.2.2.2.2 _ (Or.inr y.prop)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr hκ.le)
      (meanL1_nonneg _))).2 fun i => ?_
    change |(N : ℝ) * ⟪T (Pi.single i 1), b.adjoint y.val⟫_ℝ| ≤ _
    rw [abs_mul, abs_of_pos hN']
    calc
      _ ≤ (N : ℝ) * (‖T (Pi.single i 1)‖ * ‖b.adjoint y.val‖) := by
        apply mul_le_mul_of_nonneg_left _ hN'.le
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (T (Pi.single i 1)) (b.adjoint y.val)
      _ ≤ (N : ℝ) * ((1 / (N : ℝ)) * ‖b.adjoint y.val‖) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hN'.le
        simpa only [meanL1_single_one] using hT (Pi.single i 1)
      _ = ‖b.adjoint y.val‖ := by field_simp
      _ ≤ _ := hy

private theorem extend_to_coordinates {d N : ℕ} (b : ACBlock d) (A : b.V →ₗ[ℝ] Coordinates N)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ x, ‖A x‖ ≤ C * meanL1 x.val) :
    ∃ Z : Coordinates b.N →ₗ[ℝ] Coordinates N,
      (∀ x : b.V, Z x.val = A x) ∧ ∀ y, ‖Z y‖ ≤ C * meanL1 y := by
  let μ := meanL1Seminorm b.N
  let s := Seminorm.of (fun y => C * μ y)
    (fun y z => (mul_le_mul_of_nonneg_left (map_add_le_add μ y z) hC).trans_eq (mul_add _ _ _))
    (fun a y => by rw [map_smul_eq_mul]; ring)
  have ext (t : Fin N) : ∃ z : Coordinates b.N →ₗ[ℝ] ℝ,
      (∀ x : b.V, z x.val = A x t) ∧ ∀ y, |z y| ≤ C * meanL1 y := by
    apply Module.Dual.exists_extension_of_le_seminorm_real b.V ((LinearMap.proj t).comp A)
      (p := s)
    intro x
    change A x t ≤ C * meanL1 x.val
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (A x) t).trans (hA x)
  choose z hz hz' using ext
  refine ⟨LinearMap.pi z, fun x => funext fun t => hz t x, fun y => ?_⟩
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hC (meanL1_nonneg y))).2 fun t => hz' t y

/-- Lift the prescribed coordinates on an earlier quotient while respecting its old values. -/
theorem earlier_quotient_coordinate_lift {d e : ℕ} (b : ACBlock d) (c : ACBlock e)
    {κ M a B : ℝ} (hb : b.admissible κ) (hc : c.admissible κ) (hκ : 0 < κ)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hB : a + M * (κ⁻¹ + a) ≤ B)
    (hext : ACBlock.extension c.S b.R M) (A : b.V →ₗ[ℝ] c.V)
    (hA : ∀ v, ‖A v‖ ≤ a * meanL1 v.val)
    (T : Coordinates b.N →ₗ[ℝ] Hilb ℝ e) (hT : ∀ z, ‖T z‖ ≤ meanL1 z)
    (hcompat : ∀ v : b.V, c.adjoint (A v).val = T v.val) :
    ∃ Z : Coordinates b.N →ₗ[ℝ] c.V,
      (∀ v : b.V, Z v.val = A v) ∧
      (∀ x, c.adjoint (Z x).val = T x) ∧ ∀ x, ‖Z x‖ ≤ B * meanL1 x := by
  obtain ⟨p, hp, hpnorm⟩ := transpose_inner_map c T b.positive hT hκ hc
  obtain ⟨Z₀, hZ₀, hZ₀norm⟩ := extend_to_coordinates b (c.V.subtype.comp A) ha hA
  let p₀ := meanPairTranspose Z₀
  have hp₀ (y : Coordinates c.N) (v : b.V) : meanPair v.val (p₀ y) = meanPair y (A v).val := by
    rw [meanPairTranspose_pairing b.positive Z₀, hZ₀]
    exact meanPair_swap _ _
  have hp₀norm := meanPairTranspose_bound b.positive Z₀ ha hZ₀norm
  let diff : c.S →ₗ[ℝ] Coordinates b.N := p - p₀.comp c.S.subtype
  have hdiff (y : c.S) : diff y ∈ b.R := by
    apply block_mem_R_of_orthogonal_V b hb
    intro v hv
    let w : b.V := ⟨v,hv⟩
    rw [meanPair_swap v]
    change meanPairLeft v (p y - p₀ y.val) = 0
    rw [map_sub]
    change meanPair (p y) v - meanPair (p₀ y.val) v = 0
    rw [meanPair_swap (p y), meanPair_swap (p₀ y.val)]
    rw [hp, hp₀ y.val w, meanPair_S_V_eq_inner_adjoint c hc y.prop (A w).prop]
    rw [hcompat w]
    exact sub_self _
  let dR := diff.codRestrict b.R hdiff
  have hdRnorm (y : c.S) : ‖dR y‖ ≤ (κ⁻¹ + a) * meanL1 y.val := by
    change ‖p y - p₀ y.val‖ ≤ _
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hpnorm y) (hp₀norm y.val))
  obtain ⟨p₁, hp₁, hp₁norm⟩ := hext dR (κ⁻¹ + a)
    (add_nonneg (inv_nonneg.mpr hκ.le) ha) hdRnorm
  let pAll := p₀ + b.R.subtype.comp p₁
  have hAllS (y : c.S) : pAll y.val = p y := by
    have h₁ := congrArg Subtype.val (hp₁ y)
    change (p₁ y.val).val = p y - p₀ y.val at h₁
    change p₀ y.val + (p₁ y.val).val = p y
    rw [h₁]
    abel
  have hAllB (y : Coordinates c.N) : ‖pAll y‖ ≤ B * meanL1 y := by
    change ‖p₀ y + (p₁ y).val‖ ≤ _
    calc
      _ ≤ a * meanL1 y + M * (κ⁻¹ + a) * meanL1 y :=
        (norm_add_le _ _).trans (add_le_add (hp₀norm y) (hp₁norm y))
      _ ≤ B * meanL1 y := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hB (meanL1_nonneg _)
  have B_nonneg : 0 ≤ B :=
    (add_nonneg ha (mul_nonneg hM (add_nonneg (inv_nonneg.mpr hκ.le) ha))).trans hB
  let Zraw := meanPairTranspose pAll
  have hZpair (x : Coordinates b.N) (y : Coordinates c.N) :
      meanPair y (Zraw x) = meanPair x (pAll y) :=
    (meanPairTranspose_pairing c.positive pAll y x).trans (meanPair_swap _ _)
  have hZmem (x : Coordinates b.N) : Zraw x ∈ c.V := by
    apply block_mem_V_of_orthogonal_R c hc
    intro y hy
    have hyS : y ∈ c.S := (show c.R ≤ c.S from le_sup_right) hy
    rw [meanPair_swap, hZpair, hAllS ⟨y,hyS⟩, hp,
      block_adjoint_zero_on_R c hc hy, inner_zero_left]
  let Z := Zraw.codRestrict c.V hZmem
  refine ⟨Z, ?_, ?_, meanPairTranspose_bound c.positive pAll B_nonneg hAllB⟩
  · intro v
    apply Subtype.ext
    apply eq_of_meanPair_eq c.positive
    intro y
    rw [show (Z v.val).val = Zraw v.val from rfl, hZpair]
    rw [meanPair_swap v.val]
    change meanPairLeft v.val (p₀ y + (p₁ y).val) = _
    rw [map_add]
    change meanPair (p₀ y) v.val + meanPair (p₁ y).val v.val = _
    rw [meanPair_swap (p₀ y), meanPair_swap (p₁ y).val]
    rw [hp₀, block_orthogonal_V_R b hb v.prop (p₁ y).prop, add_zero]
  · intro x
    apply ext_inner_left ℝ
    intro y
    have hyS : c.I y ∈ c.S := (show c.H ≤ c.S from le_sup_left)
      (LinearMap.mem_range_self _ _)
    rw [inner_adjoint, show (Z x).val = Zraw x from rfl, hZpair,
      hAllS ⟨c.I y,hyS⟩, hp, block_adjoint_is_leftInverse c hc]

theorem opNorm_le_one_of_coordinateBound {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E →L[ℝ] Hilb ℝ d} (hF : CoordinateBound F) :
    ‖F‖ ≤ 1 := by
  apply F.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  calc
    (∑ i, ‖F x i‖ ^ 2) ≤ ∑ i : Fin d, (‖(EuclideanSpace.proj i).comp F‖ * ‖x‖) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (((EuclideanSpace.proj i).comp F).le_opNorm x) 2
    _ = (∑ i : Fin d, ‖(EuclideanSpace.proj i).comp F‖ ^ 2) * ‖x‖ ^ 2 := by
      simp only [mul_pow, Finset.sum_mul]
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hF

theorem extend_earlier_quotient_lift {d e : ℕ} (b : ACBlock d) (c : ACBlock e)
    {κ M η B : ℝ} (hb : b.admissible κ) (hc : c.admissible κ) (hκ : 0 < κ)
    (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hsmall : (1 + M) * (2 * η / κ) ≤ 1 / 2) (hB : 2 * M / κ ≤ B)
    (hext : ACBlock.extension c.S b.R M) {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {P Q : Submodule ℝ X}
    {D : Hilb ℝ d →L[ℝ] X} (hstep : QuotientStep η b D P Q)
    (F : Q →L[ℝ] Hilb ℝ e) (hF : CoordinateBound F)
    (A : P →L[ℝ] c.V) (hAnorm : ‖A‖ ≤ B)
    (hA : ∀ (x : P) (hx : x.val ∈ Q), c.adjoint (A x).val = F ⟨x.val,hx⟩) :
    ∃ W : Q →L[ℝ] c.V, ‖W‖ ≤ B ∧
      (∀ q, c.adjoint (W q).val = F q) ∧
      ∀ (x : P) (hx : x.val ∈ Q), W ⟨x.val,hx⟩ = A x := by
  obtain ⟨hDnorm, hD, C, hQ, hC, hn⟩ := hstep
  have hB₀ := (norm_nonneg A).trans hAnorm
  have hCP (v : b.V) : C v.val ∈ P := by rw [hC _ v.prop]; exact P.smul_mem _ (hD _)
  have hCQ (x : Coordinates b.N) : C x ∈ Q :=
    (show LinearMap.range C ≤ Q from le_sup_right.trans hQ.ge) (LinearMap.mem_range_self _ _)
  have hCp : P ≤ Q := le_sup_left.trans hQ.ge
  let Cₚ := (C.comp b.V.subtype).codRestrict P hCP
  let Cq := C.codRestrict Q hCQ
  let A₁ := A.toLinearMap.comp Cₚ
  let T := F.toLinearMap.comp Cq
  let θ := 2 * η / κ
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  let a := θ * B
  have ha : 0 ≤ a := mul_nonneg hθ hB₀
  have haB : a + M * (κ⁻¹ + a) ≤ B := by
    calc
      _ = M / κ + ((1 + M) * θ) * B := by dsimp [a]; ring
      _ ≤ B / 2 + (1 / 2) * B := by
        apply add_le_add _ (mul_le_mul_of_nonneg_right hsmall hB₀)
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        convert hB using 1
        ring
      _ = _ := by ring
  have hA₁ (v : b.V) : ‖A₁ v‖ ≤ a * meanL1 v.val := by
    have hDθ : ‖C v.val‖ ≤ θ * meanL1 v.val := by
      rw [hC _ v.prop, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
      calc
        _ ≤ η * (2 * ‖b.adjoint v.val‖) :=
          mul_le_mul_of_nonneg_left (D.le_of_opNorm_le hDnorm _) hη
        _ ≤ η * (2 * (meanL1 v.val / κ)) := by
          gcongr
          exact adjoint_le_meanL1_div b hb hκ v.prop
        _ = _ := by dsimp [θ]; ring
    exact ((A.le_of_opNorm_le hAnorm (Cₚ v)).trans
      (mul_le_mul_of_nonneg_left hDθ hB₀)).trans_eq (by dsimp [a]; ring)
  have hCnorm (x : Coordinates b.N) : ‖C x‖ ≤ meanL1 x := by
    have h := hn 0 P.zero_mem x
    rw [zero_add] at h
    rw [h]
    have hlow : BddBelow (Set.range (fun v : b.V => ‖(0 : X) - η • D (b.adjoint v.val)‖ +
        meanL1 (x + v.val))) := ⟨0, Set.forall_mem_range.mpr
          (fun _ => add_nonneg (norm_nonneg _) (meanL1_nonneg _))⟩
    have hadj : b.adjoint (0 : Coordinates b.N) = 0 := (blockAdjointLinear b).map_zero
    simpa [hadj] using ciInf_le hlow (0 : b.V)
  have hT (x : Coordinates b.N) : ‖T x‖ ≤ meanL1 x :=
    ((F.le_of_opNorm_le (opNorm_le_one_of_coordinateBound hF) (Cq x)).trans_eq (one_mul _)).trans (hCnorm x)
  have hcompat (v : b.V) : c.adjoint (A₁ v).val = T v.val := hA (Cₚ v) (hCQ v.val)
  obtain ⟨Z, hZold, hZadj, hZnorm⟩ :=
    earlier_quotient_coordinate_lift b c hb hc hκ ha hM haB hext A₁ hA₁ T hT hcompat
  obtain ⟨W, hWnorm, hW⟩ := glue_quotient_operator C hQ hD hC hn A Z hAnorm hZnorm
    (fun v _ => hZold v)
  refine ⟨W, hWnorm, ?_, fun x hx => ?_⟩
  · intro q
    have hq : q.val ∈ P ⊔ LinearMap.range C := hQ.le q.prop
    obtain ⟨x, hx, z, ⟨y,rfl⟩, heq⟩ := Submodule.mem_sup.mp hq
    have hq' : (⟨x + C y, heq.symm ▸ q.prop⟩ : Q) = q := Subtype.ext heq
    rw [← hq', hW ⟨x,hx⟩ y (heq.symm ▸ q.prop)]
    have H : (⟨x + C y, heq.symm ▸ q.prop⟩ : Q) = ⟨x,hCp hx⟩ + Cq y := Subtype.ext rfl
    rw [H, map_add]
    change (blockAdjointLinear c).comp c.V.subtype (A ⟨x,hx⟩ + Z y) = _
    rw [map_add]
    exact congrArg₂ (· + ·) (hA ⟨x,hx⟩ (hCp hx)) (hZadj y)
  · have h0 : x.val + C 0 ∈ Q := by simpa using hx
    have he := hW x 0 h0
    have hh : (⟨x.val + C 0,h0⟩ : Q) = ⟨x.val,hx⟩ := Subtype.ext (by simp)
    simpa [hh] using he

end ScalarPlusNuclear.Proofs