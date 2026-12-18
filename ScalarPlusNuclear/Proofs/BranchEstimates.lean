import ScalarPlusNuclear.Families
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic

noncomputable section

namespace ScalarPlusNuclear.Proofs

theorem trace_eq_sum_coordinates {d : ℕ} (A : Hilb ℝ d →L[ℝ] Hilb ℝ d) :
    LinearMap.trace ℝ (Hilb ℝ d) A.toLinearMap =
      ∑ a : Fin d, A (unitVec ℝ a) a := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVec]
  rfl

def assembleCoordinates {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} (f : Fin d → Dual ℝ Y) : Y →L[ℝ] Hilb ℝ d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi f)

@[simp]
theorem assembleCoordinates_apply {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} (f : Fin d → Dual ℝ Y) (y : Y) (i : Fin d) :
    assembleCoordinates f y i = f i y := rfl

theorem coordinateBound_assemble {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} (f : Fin d → Dual ℝ Y) (hf : (∑ i, ‖f i‖ ^ 2) ≤ 1) :
    CoordinateBound (assembleCoordinates f) := by
  have heq (i : Fin d) : (EuclideanSpace.proj i).comp (assembleCoordinates f) = f i := by
    ext y
    rfl
  simpa only [CoordinateBound, heq] using hf

theorem exists_coordinate_test {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} (y : Fin d → Y) :
    ∃ F : Y →L[ℝ] Hilb ℝ d, CoordinateBound F ∧
      (∑ a : Fin d, F (y a) a) = Real.sqrt (∑ a : Fin d, ‖y a‖ ^ 2) := by
  classical
  let B := Real.sqrt (∑ a : Fin d, ‖y a‖ ^ 2)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hs : B ^ 2 = ∑ a : Fin d, ‖y a‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hz : B = 0
  · exact ⟨0, by simp [CoordinateBound], by simpa only [zero_apply,
      PiLp.zero_apply, Finset.sum_const_zero] using hz.symm⟩
  have hp : 0 < B := lt_of_le_of_ne hB (Ne.symm hz)
  choose g hg hg' using fun a : Fin d => exists_dual_vector'' ℝ (y a)
  let f : Fin d → Dual ℝ Y := fun a => (‖y a‖ / B) • g a
  have hn (a : Fin d) : ‖f a‖ ≤ ‖y a‖ / B := by
    have hw : 0 ≤ ‖y a‖ / B := div_nonneg (norm_nonneg _) hB
    simp only [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
    exact mul_le_of_le_one_right hw (hg a)
  refine ⟨assembleCoordinates f, coordinateBound_assemble f ?_, ?_⟩
  · calc
      (∑ a, ‖f a‖ ^ 2) ≤ ∑ a, (‖y a‖ / B) ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hn a) 2
      _ = 1 := by simp_rw [div_pow, ← Finset.sum_div, ← hs, div_self (pow_ne_zero _ hz)]
  · simp only [assembleCoordinates_apply, f, smul_apply, smul_eq_mul, hg']
    calc
      (∑ a : Fin d, ‖y a‖ / B * ‖y a‖) = (∑ a : Fin d, ‖y a‖ ^ 2) / B := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => by ring
      _ = B := by rw [← hs, sq, mul_div_cancel_right₀ _ hz]

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem column_bound_of_traceBound {d : ℕ} (D : Hilb ℝ d →L[ℝ] X)
    (T : X →L[ℝ] Y) (K : ℝ)
    (ht : ∀ (F : Y →L[ℝ] Hilb ℝ d), CoordinateBound F → TraceBound D T F K) :
    Real.sqrt (∑ a : Fin d, ‖T (D (unitVec ℝ a))‖ ^ 2) ≤ K * ‖T‖ := by
  obtain ⟨F, hF, htest⟩ := exists_coordinate_test (fun a : Fin d => T (D (unitVec ℝ a)))
  have h := ht F hF
  rw [TraceBound, trace_eq_sum_coordinates] at h
  change |∑ a : Fin d, F (T (D (unitVec ℝ a))) a| ≤ K * ‖T‖ at h
  exact htest ▸ (le_abs_self _).trans h

theorem infinite_skipped_occurrences {r : ACRun} {spaces : Branch → Space ℝ}
    {c : ∀ α, Construction r (spaces α).carrier} (hc : TreeIndices (X := spaces) c)
    {α β : Branch} (hab : α ≠ β) (i k : ℕ) (hi : 0 < i) :
    Set.Infinite {j | (c β).skips j ∧ ∃ n, Scheduled n i k ∧ (c α).idx n i k = j} := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, α l ≠ β l := by
    by_contra! hn
    exact hab (funext hn)
  let n := fun t : ℕ => max (max i (k + 1)) (l + 1) + t
  let φ := fun t => (c α).idx (n t) i k
  have hsch (t : ℕ) : Scheduled (n t) i k := by
    dsimp [Scheduled, n]
    omega
  have hl' (t : ℕ) : l < n t := by
    dsimp [n]
    omega
  have hmono : StrictMono φ := by
    intro t u htu
    have hlt : n t < n u := Nat.add_lt_add_left htu _
    exact (c α).ordered _ _ _ _ _ _ (hsch t) (hsch u) (Or.inl hlt)
  apply Set.infinite_of_injective_forall_mem hmono.injective
  intro t
  refine ⟨?_, n t, hsch t, rfl⟩
  intro m p q hmpq heq
  exact hl ((hc α β _ _ _ _ _ _ (hsch t) hmpq).1 heq.symm |>.2.2.2 l (hl' t))

end ScalarPlusNuclear.Proofs
