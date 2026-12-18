import ScalarPlusNuclear.Proofs.FiniteConvexDomination
import ScalarPlusNuclear.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas

noncomputable section

open Set Topology

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem piTwoBound_identity_homogeneous {C : ℝ}
    (hC : PiTwoBound (ContinuousLinearMap.id 𝕜 X) C) {d : ℕ} (L : Hilb 𝕜 d →L[𝕜] X) :
    Real.sqrt (∑ i, ‖L (unitVec 𝕜 i)‖ ^ 2) ≤ C * ‖L‖ := by
  by_cases hL : L = 0
  · simp [hL]
  have hn : 0 < ‖L‖ := norm_pos_iff.mpr hL
  let L' := ((‖L‖⁻¹ : ℝ) : 𝕜) • L
  have hL' : ‖L'‖ ≤ 1 := by
    change ‖((‖L‖⁻¹ : ℝ) : 𝕜) • L‖ ≤ 1
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have h := hC.2 d L' hL'
  have hNorm (i : Fin d) : ‖L' (unitVec 𝕜 i)‖ = ‖L‖⁻¹ * ‖L (unitVec 𝕜 i)‖ := by
    change ‖((‖L‖⁻¹ : ℝ) : 𝕜) • L (unitVec 𝕜 i)‖ = _
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  change Real.sqrt (∑ i, ‖L' (unitVec 𝕜 i)‖ ^ 2) ≤ C at h
  simp only [hNorm, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr hn.le)] at h
  simpa only [mul_comm ‖L‖ C] using (inv_mul_le_iff₀ hn).mp h

private theorem exists_dual_weighted [FiniteDimensional 𝕜 X] {C : ℝ}
    (hC : PiTwoBound (ContinuousLinearMap.id 𝕜 X) C) {d : ℕ}
    (x : Fin d → X) (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ g : Dual 𝕜 X, ‖g‖ ≤ 1 ∧ (∑ i, w i * ‖x i‖ ^ 2) ≤ C ^ 2 * ∑ i, w i * ‖g (x i)‖ ^ 2 := by
  let V (g : Dual 𝕜 X) := ∑ i, w i * ‖g (x i)‖ ^ 2
  have hcont : Continuous V := continuous_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.apply 𝕜 𝕜 (x i)).continuous.norm.pow _).const_mul _
  let B := Metric.closedBall (0 : Dual 𝕜 X) 1
  have : ProperSpace (Dual 𝕜 X) := FiniteDimensional.proper_rclike 𝕜 _
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBn : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨g, hg, hgmax⟩ := hB.exists_isMaxOn hBn hcont.continuousOn
  have hgNorm : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg
  let q (i : Fin d) := Real.sqrt (w i)
  let b := (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis
  let L : Hilb 𝕜 d →L[𝕜] X := LinearMap.toContinuousLinearMap
    (b.constr 𝕜 fun i => (q i : 𝕜) • x i)
  have hLz (z : Hilb 𝕜 d) : L z = ∑ i, z i • ((q i : 𝕜) • x i) := by
    change (b.constr 𝕜 (fun i => (q i : 𝕜) • x i)) z = _
    rw [b.constr_apply_fintype 𝕜]
    rfl
  have hLi (i : Fin d) : L (unitVec 𝕜 i) = (q i : 𝕜) • x i := by
    rw [show unitVec 𝕜 i = b i from (EuclideanSpace.basisFun_apply (𝕜 := 𝕜) (Fin d) i).symm]
    change (b.constr 𝕜 (fun i => (q i : 𝕜) • x i)) (b i) = _
    exact b.constr_basis 𝕜 (fun i => (q i : 𝕜) • x i) i
  have hbound : ‖L‖ ≤ Real.sqrt (V g) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro z
    obtain ⟨f, hf, hfEq⟩ := exists_dual_vector'' 𝕜 (L z)
    have hfn : ‖L z‖ = ‖f (L z)‖ := by
      rw [hfEq, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    have hfmax : V f ≤ V g := hgmax (mem_closedBall_zero_iff.mpr hf)
    have hVf : (∑ i, (q i * ‖f (x i)‖) ^ 2) = V f := by
      simp [V, q, mul_pow, Real.sq_sqrt (hw _)]
    calc
      _ = ‖f (L z)‖ := hfn
      _ ≤ ∑ i, ‖z i‖ * (q i * ‖f (x i)‖) := by
        rw [hLz, map_sum]
        apply norm_sum_le_of_le
        intro i _
        simp only [map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, q,
          abs_of_nonneg (Real.sqrt_nonneg _), le_rfl]
      _ ≤ Real.sqrt (∑ i, ‖z i‖ ^ 2) * Real.sqrt (∑ i, (q i * ‖f (x i)‖) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = ‖z‖ * Real.sqrt (V f) := by rw [hVf, ← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt (V g) * ‖z‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hfmax) (norm_nonneg _)
  have hsum : (∑ i, ‖L (unitVec 𝕜 i)‖ ^ 2) = ∑ i, w i * ‖x i‖ ^ 2 := by
    simp only [hLi, norm_smul, RCLike.norm_ofReal, q, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.sq_sqrt (hw i)]
  have hsNonneg : 0 ≤ ∑ i, w i * ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hVNonneg : 0 ≤ V g := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have h := (piTwoBound_identity_homogeneous hC L).trans (mul_le_mul_of_nonneg_left hbound hC.1)
  rw [hsum] at h
  have hp := (Real.sqrt_le_iff.mp h).2
  rw [mul_pow, Real.sq_sqrt hVNonneg] at hp
  exact ⟨g, hgNorm, hp⟩

/-- Finite Pietsch domination by a Hilbert-valued map whose coordinate functionals are extended
along an isometric embedding. -/
theorem finitePietschAlong {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [FiniteDimensional 𝕜 X] (e₀ : X →ₗᵢ[𝕜] Y)
    (hext : ∀ f : Dual 𝕜 X, ∃ g : Dual 𝕜 Y, ‖g‖ ≤ ‖f‖ ∧ ∀ x, g (e₀ x) = f x)
    {C : ℝ} (hpos : 0 < C)
    (hC : PiTwoBound (ContinuousLinearMap.id 𝕜 X) C) {d : ℕ} (x : Fin d → X) {ε : ℝ}
    (hε : 0 < ε) : ∃ (m : ℕ) (J : Y →L[𝕜] Hilb 𝕜 m), ‖J‖ ≤ 1 ∧
      ∀ i, ‖x i‖ ^ 2 / C ^ 2 - ε ≤ ‖J (e₀ (x i))‖ ^ 2 := by
  let V (g : Dual 𝕜 X) (i : Fin d) := ‖g (x i)‖ ^ 2
  let B := Metric.closedBall (0 : Dual 𝕜 X) 1
  let S := V '' B
  have hVcont : Continuous V := continuous_pi fun i =>
    (ContinuousLinearMap.apply 𝕜 𝕜 (x i)).continuous.norm.pow _
  have : ProperSpace (Dual 𝕜 X) := FiniteDimensional.proper_rclike 𝕜 _
  have hS : Bornology.IsBounded S := ((isCompact_closedBall _ _).image hVcont).isBounded
  let a (i : Fin d) := ‖x i‖ ^ 2 / C ^ 2
  have ha : ∃ z ∈ closure (convexHull ℝ S), a ≤ z := by
    apply exists_mem_closure_convexHull_ge hS a
    intro w hw
    obtain ⟨g, hg, hwg⟩ := exists_dual_weighted hC x w hw
    refine ⟨V g, ⟨g, mem_closedBall_zero_iff.mpr hg, rfl⟩, ?_⟩
    simp only [a, V, ← mul_div_assoc, ← Finset.sum_div]
    rw [div_le_iff₀ (sq_pos_of_pos hpos), mul_comm]
    exact hwg
  obtain ⟨z, hz, hza⟩ := ha
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hz ε hε
  obtain ⟨ι, _, w, P, hw, hwSum, hP, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hp
  choose f hf hFeq using hP
  choose g hg hGeq using fun j => hext (f j)
  let m := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let q (j : Fin m) := Real.sqrt (w (e j))
  let J : Y →L[𝕜] Hilb 𝕜 m := ∑ j, (((q j : 𝕜) • g (e j))).smulRight (unitVec 𝕜 j)
  have hJ_eval (y : Y) (j : Fin m) : (J y) j = (q j : 𝕜) * g (e j) y := by
    classical
    simp [J, unitVec, EuclideanSpace.single, Pi.single_apply, mul_ite]
  have hJ_sq (y : Y) : ‖J y‖ ^ 2 = ∑ j, w j * ‖g j y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hJ_eval, norm_mul, RCLike.norm_ofReal, q, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    simp_rw [Real.sq_sqrt (hw _)]
    exact e.sum_comp (fun j => w j * ‖g j y‖ ^ 2)
  have hJ : ‖J‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hJ_sq]
    calc
      _ ≤ ∑ j, w j * ‖y‖ ^ 2 := Finset.sum_le_sum fun j _ => by
        apply mul_le_mul_of_nonneg_left _ (hw j)
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
        exact ((g j).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _)
          ((hg j).trans (mem_closedBall_zero_iff.mp (hf j))))
      _ = _ := by rw [← Finset.sum_mul, hwSum, one_mul]
  refine ⟨m, J, hJ, fun i => ?_⟩
  let p := ∑ j, w j • P j
  have hi : ‖z i - p i‖ < ε :=
    (norm_le_pi_norm (z - p) i).trans_lt (by simpa [p, dist_eq_norm] using hdist)
  have hpJ : p i = ‖J (e₀ (x i))‖ ^ 2 := by
    rw [hJ_sq]
    simp only [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hGeq, ← hFeq, V]
  rw [← hpJ]
  have hzi := hza i
  have hpzi := (le_abs_self (z i - p i)).trans hi.le
  linarith

/-- Finite Pietsch domination with arbitrarily small slack on a fixed finite test set. -/
theorem finitePietsch [FiniteDimensional 𝕜 X] {C : ℝ} (hpos : 0 < C)
    (hC : PiTwoBound (ContinuousLinearMap.id 𝕜 X) C) {d : ℕ} (x : Fin d → X) {ε : ℝ}
    (hε : 0 < ε) : ∃ (m : ℕ) (J : X →L[𝕜] Hilb 𝕜 m), ‖J‖ ≤ 1 ∧
      ∀ i, ‖x i‖ ^ 2 / C ^ 2 - ε ≤ ‖J (x i)‖ ^ 2 :=
  finitePietschAlong (LinearIsometry.id : X →ₗᵢ[𝕜] X) (fun f => ⟨f, le_rfl, fun _ => rfl⟩) hpos hC x hε

end ScalarPlusNuclear.Proofs
