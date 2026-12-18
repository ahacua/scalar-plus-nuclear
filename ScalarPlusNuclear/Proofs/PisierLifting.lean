import ScalarPlusNuclear.Proofs.CotypeBounds
import ScalarPlusNuclear.Proofs.RieszWalsh
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section

open Filter Topology
open scoped BigOperators

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem dual_l2_bound_of_tests {ι : Type} [Fintype ι] (f : ι → Dual ℝ X)
    {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x : ι → X, (∑ i, ‖x i‖ ^ 2) ≤ 1 → (∑ i, f i (x i)) ≤ D) :
    Real.sqrt (∑ i, ‖f i‖ ^ 2) ≤ D := by
  let R := Real.sqrt (∑ i, ‖f i‖ ^ 2)
  change R ≤ D
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  by_cases hz : R = 0
  · rwa [hz]
  let a (i : ι) := ‖f i‖ / R
  have ha i : 0 ≤ a i := div_nonneg (norm_nonneg _) hR
  have hR₂ : R ^ 2 = ∑ i, ‖f i‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have ha₂ : (∑ i, a i ^ 2) = 1 := by
    simp only [a, div_pow, ← Finset.sum_div, ← hR₂, div_self (pow_ne_zero _ hz)]
  have ha₁ (i : ι) : a i ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one
    rw [one_pow, ← ha₂]
    exact Finset.single_le_sum (f := fun i => a i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hRsum : (∑ i, a i * ‖f i‖) = R := by
    have heq (i : ι) : a i * ‖f i‖ = ‖f i‖ ^ 2 / R := by dsimp [a]; ring
    rw [Finset.sum_congr rfl (fun i _ => heq i), ← Finset.sum_div, ← hR₂]
    field_simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (Fintype.card ι + 1 : ℝ)
  have hδ : 0 < δ := div_pos hε (by positivity)
  choose y hy hy' using fun i => exists_unitBall_apply_approx (f i) hδ
  let x (i : ι) := a i • y i
  have hx₀ (i : ι) : ‖x i‖ ≤ a i := by
    change ‖a i • y i‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (ha _)]
    exact mul_le_of_le_one_right (ha _) (hy i)
  have hx' : (∑ i, ‖x i‖ ^ 2) ≤ 1 := by
    rw [← ha₂]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx₀ i) 2
  have hδsum : δ * (∑ i, a i) ≤ ε := by
    have hsum : (∑ i, a i) ≤ Fintype.card ι := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha₁ i)
    have heq : δ * (Fintype.card ι + 1 : ℝ) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hsum hδ.le]
  calc
    R = ∑ i, a i * ‖f i‖ := hRsum.symm
    _ ≤ ∑ i, a i * (f i (y i) + δ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy' i) (ha i)
    _ = (∑ i, f i (x i)) + δ * (∑ i, a i) := by
      simp only [x, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ _ := add_le_add (h x hx') hδsum

private def piLpSingleCLM {ι : Type} [DecidableEq ι] [Fintype ι] (i : ι) :
    X →L[ℝ] PiLp 2 (fun _ : ι => X) :=
  let s := ((WithLp.linearEquiv 2 ℝ (ι → X)).symm.toLinearMap).comp
     (LinearMap.single ℝ (fun _ : ι => X) i)
  s.mkContinuous 1 fun x => by
    change ‖(PiLp.single 2 i x : PiLp 2 (fun _ : ι => X))‖ ≤ 1 * ‖x‖
    rw [PiLp.norm_single, one_mul]

private theorem piLpSingleCLM_apply {ι : Type} [DecidableEq ι] [Fintype ι] (i : ι) (x : X) :
    piLpSingleCLM i x = PiLp.single 2 i x := rfl

private theorem piLp_sum_single {ι : Type} [DecidableEq ι] [Fintype ι] (x : ι → X) :
    (∑ i, piLpSingleCLM i (x i)) = (WithLp.toLp 2 x : PiLp 2 (fun _ : ι => X)) := by
  have h := congrArg (WithLp.toLp 2) (LinearMap.sum_single_apply (fun _ : ι => X) x)
  simpa only [← PiLp.toLp_single, piLpSingleCLM_apply, WithLp.toLp_sum] using h

private theorem piLp_dual_coordinates_l2 {ι : Type} [DecidableEq ι] [Fintype ι]
    (G : Dual ℝ (PiLp 2 (fun _ : ι => X))) :
    Real.sqrt (∑ i, ‖G.comp (piLpSingleCLM i)‖ ^ 2) ≤ ‖G‖ := by
  refine dual_l2_bound_of_tests (fun i => G.comp (piLpSingleCLM i)) (norm_nonneg _) fun x hx => ?_
  have hs : (∑ i, (G.comp (piLpSingleCLM i)) (x i)) = G (WithLp.toLp 2 x) := by
    simp only [ContinuousLinearMap.comp_apply, ← map_sum, piLp_sum_single]
  rw [hs]
  refine (le_abs_self _).trans ((G.le_opNorm _).trans ?_)
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one
  rwa [PiLp.norm_sq_eq_of_L2, one_pow]

private def signSynthesis {d : ℕ} :
    (Fin d → X) →ₗ[ℝ] PiLp 2 (fun _ : Fin d → Bool => X) :=
  ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap).comp
    (LinearMap.pi fun e => ∑ i : Fin d, (if e i then (1 : ℝ) else -1) • LinearMap.proj i)

private theorem signSynthesis_eval {d : ℕ} (x : Fin d → X) (e : Fin d → Bool) :
    signSynthesis x e = ∑ i, (if e i then (1 : ℝ) else -1) • x i := by
  change (∑ i : Fin d, (if e i then (1 : ℝ) else -1) •
    (LinearMap.proj i : (Fin d → X) →ₗ[ℝ] X)) x = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]

private theorem rademacher_le_normalized_l2 {d : ℕ} (x : Fin d → X) :
    rademacherMean x ≤ ‖signSynthesis x‖ / Real.sqrt (Fintype.card (Fin d → Bool)) := by
  let N := (Fintype.card (Fin d → Bool) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hroot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d → Bool))
    (fun _ => 1) (fun e => ‖signSynthesis x e‖)
  have hsum : Real.sqrt (∑ e, ‖signSynthesis x e‖ ^ 2) = ‖signSynthesis x‖ := by
    rw [← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg _)]
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsum] at h
  have hcard : N = (2 : ℝ) ^ d := by simp [N]
  rw [rademacherMean_eq_sign_average, ← hcard]
  simp_rw [← signSynthesis_eval]
  apply (div_le_iff₀ hN).2
  have hN₂ := Real.sq_sqrt hN.le
  calc
    _ ≤ Real.sqrt N * ‖signSynthesis x‖ := h
    _ = _ := by
      change Real.sqrt N * ‖signSynthesis x‖ = ‖signSynthesis x‖ / Real.sqrt N * N
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hroot.ne').2
      calc
        _ = ‖signSynthesis x‖ * (Real.sqrt N) ^ 2 := by ring
        _ = _ := by rw [hN₂]

/-- Dual lifting of the singleton Fourier coefficients from the finite sign cube.
The normalized L² norm is controlled by the cotype constant of the predual. -/
theorem finite_dual_rademacher_lifting {C : ℝ} (hC : 0 ≤ C)
    (hcotype : ∀ (d : ℕ) (x : Fin d → X),
      Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ C * rademacherMean x)
    {d : ℕ} (f : Fin d → Dual ℝ X) :
    ∃ g : (Fin d → Bool) → Dual ℝ X,
      (∀ (i : Fin d) (x : X), (𝔼 e : Fin d → Bool,
        (if e i then (1 : ℝ) else -1) * g e x) = f i x) ∧
      Real.sqrt ((∑ e, ‖g e‖ ^ 2) / (Fintype.card (Fin d → Bool) : ℝ)) ≤
        C * Real.sqrt (∑ i, ‖f i‖ ^ 2) := by
  classical
  let Ω := Fin d → Bool
  let L₂ := PiLp 2 (fun _ : Ω => X)
  let J : (Fin d → X) →ₗ[ℝ] L₂ := signSynthesis
  let N : ℝ := Fintype.card Ω
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hroot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  let R := Real.sqrt (∑ i, ‖f i‖ ^ 2)
  let K := C * R / Real.sqrt N
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hroot.le
  let Φ : (Fin d → X) →ₗ[ℝ] ℝ := ∑ i, (f i).toLinearMap.comp (LinearMap.proj i)
  have hΦform (x : Fin d → X) : Φ x = ∑ i, f i (x i) := by
    simp [Φ, LinearMap.sum_apply]
  have hΦ (x : Fin d → X) : ‖Φ x‖ ≤ K * ‖J x‖ := by
    rw [hΦform]
    calc
      _ ≤ ∑ i, ‖f i‖ * ‖x i‖ := norm_sum_le_of_le _ (fun i _ => (f i).le_opNorm (x i))
      _ ≤ R * Real.sqrt (∑ i, ‖x i‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ R * (C * rademacherMean x) := mul_le_mul_of_nonneg_left (hcotype d x) (Real.sqrt_nonneg _)
      _ ≤ R * (C * (‖J x‖ / Real.sqrt N)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (rademacher_le_normalized_l2 x) hC) (Real.sqrt_nonneg _)
      _ = _ := by unfold K; ring
  let J₀ := J.rangeRestrict
  have hJ₀ : DenseRange J₀ := (show Function.Surjective J₀ from fun y => by
    obtain ⟨x,hx⟩ := y.prop
    exact ⟨x,Subtype.ext hx⟩).denseRange
  let G₀ := Φ.extendOfNorm J₀
  have hG₀ : ‖G₀‖ ≤ K := LinearMap.opNorm_extendOfNorm_le hJ₀ hK hΦ
  obtain ⟨G,hG,hGnorm⟩ := exists_extension_norm_eq J.range G₀
  have hGform (x : Fin d → X) : G (J x) = Φ x :=
    (hG (J₀ x)).trans (LinearMap.extendOfNorm_eq hJ₀ ⟨K,hΦ⟩ x)
  let g₀ (e : Ω) : Dual ℝ X := G.comp (piLpSingleCLM e)
  let g (e : Ω) : Dual ℝ X := N • g₀ e
  refine ⟨g, ?_, ?_⟩
  · intro i x
    have hJ₁ : J (Pi.single i x) =
        ∑ e : Ω, (if e i then (1 : ℝ) else -1) • piLpSingleCLM e x := by
      ext e
      change signSynthesis (Pi.single i x) e = _
      rw [signSynthesis_eval]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        piLpSingleCLM_apply, PiLp.ofLp_single]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single e]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb.symm]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    have hΦ₁ : Φ (Pi.single i x) = f i x := by
      rw [hΦform, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    have he (e : Ω) : (if e i then (1 : ℝ) else -1) * g e x =
        N * G ((if e i then (1 : ℝ) else -1) • piLpSingleCLM e x) := by
      simp only [g, g₀, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, map_smul]
      ring
    rw [Fintype.expect_eq_sum_div_card]
    simp only [he, ← Finset.mul_sum, ← map_sum]
    rw [← hJ₁, hGform, hΦ₁]
    change (N * f i x) / N = _
    exact mul_div_cancel_left₀ _ hN.ne'
  · have hg₂ : (∑ e, ‖g e‖ ^ 2) / N = N * ∑ e, ‖g₀ e‖ ^ 2 := by
      simp only [g, norm_smul, Real.norm_of_nonneg hN.le, mul_pow, ← Finset.mul_sum]
      field_simp
    change Real.sqrt ((∑ e, ‖g e‖ ^ 2) / N) ≤ C * R
    rw [hg₂, Real.sqrt_mul hN.le]
    have hG₁ := (piLp_dual_coordinates_l2 G).trans (hGnorm.trans_le hG₀)
    change Real.sqrt (∑ e, ‖g₀ e‖ ^ 2) ≤ K at hG₁
    refine (mul_le_mul_of_nonneg_left hG₁ hroot.le).trans_eq ?_
    dsimp [K]
    field_simp

private def signAnalysis {d : ℕ} : PiLp 2 (fun _ : Fin d → Bool => X) →L[ℝ] (Fin d → X) :=
  (Fintype.card (Fin d → Bool) : ℝ)⁻¹ •
    (ContinuousLinearMap.pi fun i : Fin d => ∑ e : Fin d → Bool,
      (if e i then (1 : ℝ) else -1) • PiLp.proj 2 (fun _ : Fin d → Bool => X) e)

private theorem signAnalysis_eval {d : ℕ} (z : PiLp 2 (fun _ : Fin d → Bool => X)) (i : Fin d) :
    signAnalysis z i = (Fintype.card (Fin d → Bool) : ℝ)⁻¹ •
      ∑ e : Fin d → Bool, (if e i then (1 : ℝ) else -1) • z e := by
  simp only [signAnalysis, smul_apply, ContinuousLinearMap.pi_apply,
    sum_apply, PiLp.proj_apply, Pi.smul_apply]

private theorem signAnalysis_single {d : ℕ} (e : Fin d → Bool) (x : X) (i : Fin d) :
    signAnalysis (piLpSingleCLM e x) i =
      ((Fintype.card (Fin d → Bool) : ℝ)⁻¹ * (if e i then 1 else -1)) • x := by
  rw [signAnalysis_eval, Finset.sum_eq_single e]
  · rw [piLpSingleCLM_apply, PiLp.single_eq_same, smul_smul]
  · intro b _ hb
    rw [piLpSingleCLM_apply, PiLp.single_eq_of_ne 2 hb, smul_zero]
  · simp

private theorem signAnalysis_synthesis {d : ℕ} (x : Fin d → X) :
    signAnalysis (signSynthesis x) = x := by
  funext i
  rw [signAnalysis_eval]
  have hsum : (∑ e : Fin d → Bool, (if e i then (1 : ℝ) else -1) • signSynthesis x e) =
      ∑ j : Fin d, (∑ e : Fin d → Bool, (if e i then (1 : ℝ) else -1) *
        (if e j then (1 : ℝ) else -1)) • x j := by
    simp only [signSynthesis_eval, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_smul]
  rw [hsum, Finset.smul_sum]
  simp only [smul_smul]
  have hcoeff (j : Fin d) :
      (Fintype.card (Fin d → Bool) : ℝ)⁻¹ *
        (∑ e : Fin d → Bool, (if e i then (1 : ℝ) else -1) *
          (if e j then (1 : ℝ) else -1)) = if i = j then 1 else 0 := by
    rw [← div_eq_inv_mul, ← Fintype.expect_eq_sum_div_card, expect_coordinateSign_mul]
  simp only [hcoeff, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]

omit [NormedSpace ℝ X] in
private theorem synthesis_tuple_split {d : ℕ} (x : Fin d → X) :
    (∑ i, Pi.single i (x i)) = x :=
  LinearMap.sum_single_apply (fun _ : Fin d => X) x

/-- Lift prescribed singleton Fourier coefficients to the original space when
its continuous dual has cotype two. The arbitrarily small error comes from
selecting a representative of an intrinsic quotient norm. -/
theorem finite_original_rademacher_lifting {C : ℝ} (hC : 0 ≤ C)
    (hcotype : ∀ (d : ℕ) (x : Fin d → Dual ℝ X),
      Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ C * rademacherMean x)
    {d : ℕ} (x : Fin d → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (Fin d → Bool) → X,
      (∀ i, (Fintype.card (Fin d → Bool) : ℝ)⁻¹ •
        (∑ e : Fin d → Bool, (if e i then (1 : ℝ) else -1) • g e) = x i) ∧
      Real.sqrt ((∑ e, ‖g e‖ ^ 2) / (Fintype.card (Fin d → Bool) : ℝ)) ≤
        C * Real.sqrt (∑ i, ‖x i‖ ^ 2) + ε := by
  classical
  let Ω := Fin d → Bool
  let L₂ := PiLp 2 (fun _ : Ω => X)
  let J : (Fin d → X) →ₗ[ℝ] L₂ := signSynthesis
  let Q : L₂ →L[ℝ] Fin d → X := signAnalysis
  let K := Q.toLinearMap.ker
  have hclosed : IsClosed (K : Set L₂) := isClosed_singleton.preimage Q.continuous
  let _ : IsClosed (K : Set L₂) := hclosed
  let q : L₂ →L[ℝ] L₂ ⧸ K := K.mkQL
  have N_pos : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let N : ℝ := Fintype.card Ω
  have hN : 0 < N := N_pos
  have hroot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  obtain ⟨F,hF,hFtest⟩ := exists_dual_vector'' ℝ (q (J x))
  let G := F.comp q
  have hq : ‖q‖ ≤ 1 := q.opNorm_le_bound zero_le_one fun z => by
    change ‖(Submodule.Quotient.mk z : L₂ ⧸ K)‖ ≤ 1 * ‖z‖
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le K z
  have hG : ‖G‖ ≤ 1 := (F.opNorm_comp_le q).trans
    ((mul_le_mul hF hq (norm_nonneg q) zero_le_one).trans_eq (one_mul _))
  let Y (i : Fin d) := (G.toLinearMap.comp J).comp (LinearMap.single ℝ (fun _ : Fin d => X) i)
  have hJsingle (i : Fin d) (y : X) : ‖J (Pi.single i y)‖ ≤ Real.sqrt N * ‖y‖ := by
    have he (e : Ω) : ‖J (Pi.single i y) e‖ = ‖y‖ := by
      change ‖signSynthesis (Pi.single i y) e‖ = ‖y‖
      rw [signSynthesis_eval, Finset.sum_eq_single i]
      · cases e i <;> simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [PiLp.norm_eq_of_L2]
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change Real.sqrt (N * ‖y‖ ^ 2) ≤ _
    rw [Real.sqrt_mul hN.le, Real.sqrt_sq (norm_nonneg _)]
  have hY (i : Fin d) (y : X) : ‖Y i y‖ ≤ Real.sqrt N * ‖y‖ := by
    change ‖G (J (Pi.single i y))‖ ≤ _
    exact ((G.le_of_opNorm_le hG _).trans_eq (one_mul _)).trans (hJsingle i y)
  let f (i : Fin d) := (Y i).mkContinuous (Real.sqrt N) (hY i)
  have hsame (z : L₂) : G (J (Q z)) = G z := by
    have hz : J (Q z) - z ∈ K := by
      apply LinearMap.mem_ker.mpr
      change Q (J (Q z) - z) = 0
      rw [map_sub, signAnalysis_synthesis, sub_self]
    have hqz : q (J (Q z) - z) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hz
    rw [map_sub, sub_eq_zero] at hqz
    exact congrArg F hqz
  have hGsum (y : Fin d → X) : G (J y) = ∑ i, f i (y i) := by
    have h := congrArg (G.toLinearMap.comp J) (synthesis_tuple_split y)
    simp only [map_sum] at h
    exact h.symm
  let G₀ (e : Ω) := G.comp (piLpSingleCLM e)
  have hrow (e : Ω) : signSynthesis f e = N • G₀ e := by
    ext y
    rw [signSynthesis_eval, sum_apply, smul_apply]
    have h := hsame (piLpSingleCLM e y)
    rw [hGsum] at h
    change ∑ i, f i (Q (piLpSingleCLM e y) i) = G₀ e y at h
    have hAi (i : Fin d) : Q (piLpSingleCLM e y) i =
        (N⁻¹ * (if e i then 1 else -1)) • y := signAnalysis_single e y i
    simp only [hAi] at h
    simp only [map_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h
    have h' := congrArg (fun z : ℝ => N * z) h
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at h'
    simpa only [smul_apply, smul_eq_mul, N] using h'
  have hBessel := (piLp_dual_coordinates_l2 G).trans hG
  have hSynthesis : ‖signSynthesis f‖ ≤ N := by
    rw [PiLp.norm_eq_of_L2]
    simp only [hrow, norm_smul, Real.norm_of_nonneg hN.le, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN.le]
    exact mul_le_of_le_one_right hN.le hBessel
  have hRmean : rademacherMean f ≤ Real.sqrt N := (rademacher_le_normalized_l2 f).trans (by
    apply (div_le_iff₀ hroot).2
    rw [← sq, Real.sq_sqrt hN.le]
    exact hSynthesis)
  have hcut : Real.sqrt (∑ i, ‖f i‖ ^ 2) ≤ C * Real.sqrt N :=
    (hcotype d f).trans (mul_le_mul_of_nonneg_left hRmean hC)
  have hqBound : ‖q (J x)‖ ≤ Real.sqrt N * (C * Real.sqrt (∑ i, ‖x i‖ ^ 2)) := by
    change F (q (J x)) = ‖q (J x)‖ at hFtest
    rw [← hFtest]
    change G (J x) ≤ _
    rw [hGsum]
    calc
      _ ≤ ∑ i, ‖f i‖ * ‖x i‖ := Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans ((f i).le_opNorm _)
      _ ≤ Real.sqrt (∑ i, ‖f i‖ ^ 2) * Real.sqrt (∑ i, ‖x i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm (Real.sqrt N) C]
        exact mul_le_mul_of_nonneg_right hcut (Real.sqrt_nonneg _)
  obtain ⟨z,hz,hzbound⟩ := Submodule.Quotient.norm_mk_lt (q (J x))
    (mul_pos hε hroot)
  have hZ : Q z = x := by
    have h := congrArg (K.liftQ Q.toLinearMap le_rfl) hz
    change Q z = Q (J x) at h
    rwa [signAnalysis_synthesis] at h
  refine ⟨(fun e => z e), ?_, ?_⟩
  · intro i
    exact (signAnalysis_eval z i).symm.trans (congrFun hZ i)
  · rw [← PiLp.norm_sq_eq_of_L2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    apply (div_le_iff₀ hroot).2
    have H := hzbound.le.trans (add_le_add_left hqBound (ε * Real.sqrt N))
    exact H.trans_eq (by ring)

/-- Prescribed coefficients on a finite scalar orthonormal family lift to an
actual Banach-valued table whenever the corresponding dual tests are bounded.
All averages use normalized counting measure. -/
theorem finite_orthonormal_lifting_of_dual_testing {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    (φ : ι → Ω → ℝ)
    (hφ : ∀ i j, (𝔼 e : Ω, φ i e * φ j e) = if i = j then 1 else 0)
    (x : ι → X) {C : ℝ} (hC : 0 ≤ C)
    (hTest : ∀ f : ι → Dual ℝ X, |∑ i, f i (x i)| ≤
      C * Real.sqrt ((∑ e, ‖∑ i, φ i e • f i‖ ^ 2) / (Fintype.card Ω : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Ω → X,
      (∀ i, (Fintype.card Ω : ℝ)⁻¹ • (∑ e, φ i e • g e) = x i) ∧
      Real.sqrt ((∑ e, ‖g e‖ ^ 2) / (Fintype.card Ω : ℝ)) ≤ C + ε := by
  classical
  let N : ℝ := Fintype.card Ω
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hroot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  let L₂ := PiLp 2 (fun _ : Ω => X)
  let Q : L₂ →L[ℝ] (ι → X) := N⁻¹ •
    ContinuousLinearMap.pi fun i => ∑ e, φ i e • PiLp.proj 2 (fun _ : Ω => X) e
  have hQ_eval (z : L₂) (i : ι) : Q z i = N⁻¹ • ∑ e, φ i e • z e := by
    simp only [Q, smul_apply, ContinuousLinearMap.pi_apply, sum_apply, Pi.smul_apply]
    rfl
  let Jrow (i : ι) : X →L[ℝ] L₂ := ∑ e, φ i e • piLpSingleCLM e
  have hJrow (i : ι) (x : X) (e : Ω) : Jrow i x e = φ i e • x := by
    simp only [Jrow, sum_apply, smul_apply]
    change ((∑ b, φ i b • (piLpSingleCLM b x) : PiLp 2 (fun _ : Ω => X)).ofLp) e = _
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, piLpSingleCLM_apply]
    rw [Finset.sum_eq_single e]
    · rw [PiLp.single_eq_same]
    · intro b _ hb
      rw [PiLp.single_eq_of_ne 2 hb.symm, smul_zero]
    · simp
  let J : (ι → X) →ₗ[ℝ] L₂ := ∑ i,
    (Jrow i).toLinearMap.comp (LinearMap.proj i)
  have hJ_eval (y : ι → X) (e : Ω) : J y e = ∑ i, φ i e • y i := by
    simp only [J, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      ContinuousLinearMap.coe_coe]
    change ((∑ i, Jrow i (y i) : PiLp 2 (fun _ : Ω => X)).ofLp) e = _
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, hJrow]
  have hQJ (y : ι → X) : Q (J y) = y := by
    funext i
    rw [hQ_eval]
    have hsum : (∑ e, φ i e • J y e) = ∑ j, (∑ e, φ i e * φ j e) • y j := by
      simp only [hJ_eval, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    have hc (j : ι) : N⁻¹ * (∑ e, φ i e * φ j e) = if i = j then 1 else 0 := by
      rw [← div_eq_inv_mul]
      exact (Fintype.expect_eq_sum_div_card _).symm.trans (hφ i j)
    rw [hsum, Finset.smul_sum]
    simp only [smul_smul, hc, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
  let K := Q.toLinearMap.ker
  have hK : IsClosed (K : Set L₂) := isClosed_singleton.preimage Q.continuous
  let _ : IsClosed (K : Set L₂) := hK
  let q : L₂ →L[ℝ] L₂ ⧸ K := K.mkQL
  obtain ⟨F,hF,hFtest⟩ := exists_dual_vector'' ℝ (q (J x))
  let G := F.comp q
  have hq : ‖q‖ ≤ 1 := q.opNorm_le_bound zero_le_one fun z => by
    change ‖(Submodule.Quotient.mk z : L₂ ⧸ K)‖ ≤ 1 * ‖z‖
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le K z
  have hG : ‖G‖ ≤ 1 := (F.opNorm_comp_le q).trans
    ((mul_le_mul hF hq (norm_nonneg q) zero_le_one).trans_eq (one_mul _))
  let f (i : ι) : Dual ℝ X := G.comp (Jrow i)
  have hsame (z : L₂) : G (J (Q z)) = G z := by
    have hz : J (Q z) - z ∈ K := by
      apply LinearMap.mem_ker.mpr
      change Q (J (Q z) - z) = 0
      rw [map_sub, hQJ, sub_self]
    have hqz : q (J (Q z) - z) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hz
    rw [map_sub, sub_eq_zero] at hqz
    exact congrArg F hqz
  have hGsum (y : ι → X) : G (J y) = ∑ i, f i (y i) := by
    simp only [J, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      ContinuousLinearMap.coe_coe, map_sum]
    rfl
  let G₀ (e : Ω) := G.comp (piLpSingleCLM e)
  have hrow (e : Ω) : (∑ i, φ i e • f i) = N • G₀ e := by
    ext y
    have h := hsame (piLpSingleCLM e y)
    rw [hGsum] at h
    change ∑ i, f i (Q (piLpSingleCLM e y) i) = G₀ e y at h
    have hAi (i : ι) : Q (piLpSingleCLM e y) i = (N⁻¹ * φ i e) • y := by
      rw [hQ_eval, Finset.sum_eq_single e]
      · rw [piLpSingleCLM_apply, PiLp.single_eq_same, smul_smul]
      · intro b _ hb
        rw [piLpSingleCLM_apply, PiLp.single_eq_of_ne 2 hb, smul_zero]
      · simp
    simp only [hAi, map_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h
    have h' := congrArg (fun s : ℝ => N * s) h
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at h'
    simpa only [sum_apply, smul_apply, smul_eq_mul] using h'
  have hbound : Real.sqrt ((∑ e, ‖∑ i, φ i e • f i‖ ^ 2) / N) ≤ Real.sqrt N := by
    have heq : (∑ e, ‖∑ i, φ i e • f i‖ ^ 2) / N = N * ∑ e, ‖G₀ e‖ ^ 2 := by
      simp only [hrow, norm_smul, Real.norm_of_nonneg hN.le, mul_pow, ← Finset.mul_sum]
      field_simp
    rw [heq, Real.sqrt_mul hN.le]
    have hbessel := (piLp_dual_coordinates_l2 G).trans hG
    exact mul_le_of_le_one_right hroot.le hbessel
  have hdist : ‖q (J x)‖ ≤ C * Real.sqrt N := by
    change F (q (J x)) = ‖q (J x)‖ at hFtest
    rw [← hFtest]
    change G (J x) ≤ _
    rw [hGsum]
    exact (le_abs_self _).trans ((hTest f).trans (mul_le_mul_of_nonneg_left hbound hC))
  obtain ⟨z,hz,hzbound⟩ := Submodule.Quotient.norm_mk_lt (q (J x)) (mul_pos hε hroot)
  have hzQ : Q z = x := by
    have h := congrArg (K.liftQ Q.toLinearMap le_rfl) hz
    change Q z = Q (J x) at h
    rwa [hQJ] at h
  refine ⟨(fun e => z e), fun i => (hQ_eval z i).symm.trans (congrFun hzQ i), ?_⟩
  rw [← PiLp.norm_sq_eq_of_L2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  apply (div_le_iff₀ hroot).2
  exact hzbound.le.trans ((add_le_add hdist le_rfl).trans_eq (by ring))

end ScalarPlusNuclear.Proofs
