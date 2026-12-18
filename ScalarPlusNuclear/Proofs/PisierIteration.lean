import ScalarPlusNuclear.Proofs.Proposition73Reduction

noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {E H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem opNorm_le_of_piTwoBound (T : E →L[ℝ] Y) {b : ℝ} (h : PiTwoBound T b) :
    ‖T‖ ≤ b := by
  refine T.opNorm_le_bound h.1 fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let v := (‖x‖⁻¹ : ℝ) • x
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hxpos.ne']
  let L : Hilb ℝ 1 →L[ℝ] E := (EuclideanSpace.proj (0 : Fin 1)).smulRight v
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun y => ?_
    change ‖y (0 : Fin 1) • v‖ ≤ 1 * ‖y‖
    rw [norm_smul, hv, mul_one, one_mul]
    exact PiLp.norm_apply_le y _
  have hLunit : L (unitVec ℝ (0 : Fin 1)) = v := by
    simp [L, unitVec, EuclideanSpace.single]
  have htest := h.2 1 L hL
  rw [Fin.sum_univ_one, hLunit, Real.sqrt_sq (norm_nonneg _)] at htest
  change ‖T (‖x‖⁻¹ • x)‖ ≤ b at htest
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul] at htest
  exact (div_le_iff₀ hxpos).mp htest

private theorem opNorm_le_realAdjoint (V : H →L[ℝ] Y) : ‖V‖ ≤ ‖realAdjoint V‖ := by
  refine V.opNorm_le_bound (norm_nonneg (realAdjoint V)) fun x => ?_
  obtain ⟨g, hg, hval⟩ := exists_dual_vector'' ℝ (V x)
  calc
    ‖V x‖ = ‖g (V x)‖ := by rw [hval, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    _ = ‖realAdjoint V g x‖ := rfl
    _ ≤ ‖realAdjoint V g‖ * ‖x‖ := (realAdjoint V g).le_opNorm x
    _ ≤ ‖realAdjoint V‖ * ‖x‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact ((realAdjoint V).le_opNorm g).trans (mul_le_of_le_one_right (norm_nonneg _) hg)

/-- A finite Hilbert factorization with given bounds on the two summing norms. -/
structure FiniteHilbertFactorization (E Y : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  hilbert : RealHilbertSpace
  finite : FiniteDimensional ℝ hilbert.carrier
  first : E →L[ℝ] hilbert.carrier
  second : hilbert.carrier →L[ℝ] Y
  firstBound : ℝ
  secondBound : ℝ
  firstSumming : PiTwoBound first firstBound
  secondAdjointSumming : PiTwoBound (realAdjoint second) secondBound

namespace FiniteHilbertFactorization

def operator (p : FiniteHilbertFactorization E Y) : E →L[ℝ] Y :=
  p.second.comp p.first

def cost (p : FiniteHilbertFactorization E Y) : ℝ :=
  p.firstBound * p.secondBound

theorem cost_nonneg (p : FiniteHilbertFactorization E Y) : 0 ≤ p.cost :=
  mul_nonneg p.firstSumming.1 p.secondAdjointSumming.1

theorem norm_operator_le_cost (p : FiniteHilbertFactorization E Y) : ‖p.operator‖ ≤ p.cost := by
  calc
    ‖p.operator‖ ≤ ‖p.second‖ * ‖p.first‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ p.secondBound * p.firstBound :=
      mul_le_mul ((opNorm_le_realAdjoint p.second).trans
        (opNorm_le_of_piTwoBound (realAdjoint p.second) p.secondAdjointSumming))
        (opNorm_le_of_piTwoBound p.first p.firstSumming) (norm_nonneg _) p.secondAdjointSumming.1
    _ = p.cost := mul_comm _ _

end FiniteHilbertFactorization

/-- A uniform one-step decomposition into a nuclear operator and a residual
factorization of at most half the original summing cost. -/
def FinitePisierDecomposition : Prop :=
  ∀ (E Y : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    HasCotypeTwo ℝ E → HasCotypeTwo ℝ (Dual ℝ Y) →
    ∃ K : ℝ, 0 < K ∧ ∀ p : FiniteHilbertFactorization E Y,
      ∃ (N : E →L[ℝ] Y) (q : FiniteHilbertFactorization E Y),
        p.operator = N + q.operator ∧ NuclearBound N (K * p.cost) ∧ q.cost ≤ p.cost / 2

private theorem nuclearBound_iterate_finiteHilbert [CompleteSpace Y] {K : ℝ} (hK : 0 < K)
    (hStep : ∀ p : FiniteHilbertFactorization E Y,
      ∃ (N : E →L[ℝ] Y) (q : FiniteHilbertFactorization E Y),
        p.operator = N + q.operator ∧ NuclearBound N (K * p.cost) ∧ q.cost ≤ p.cost / 2)
    (p : FiniteHilbertFactorization E Y) :
    NuclearBound p.operator ((2 * K) * p.cost) := by
  choose N q hEq hN hq using hStep
  let s : ℕ → FiniteHilbertFactorization E Y := Nat.rec p (fun _ x => q x)
  let a (n : ℕ) := p.cost * (1 / 2 : ℝ) ^ n
  have ha (n : ℕ) : (s n).cost ≤ a n := by
    induction n with
    | zero => simp [a, s]
    | succ n ih =>
        change (q (s n)).cost ≤ a (n + 1)
        calc
          _ ≤ (s n).cost / 2 := hq (s n)
          _ ≤ a n / 2 := div_le_div_of_nonneg_right ih (by norm_num)
          _ = a (n + 1) := by dsimp [a]; rw [pow_succ]; ring
  have hlim_a : Tendsto a atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
    simpa [a] using tendsto_const_nhds.mul h (a := p.cost)
  have hlim_s : Tendsto (fun n => (s n).operator) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (s n).norm_operator_le_cost.trans (ha n)) hlim_a
  let u (n : ℕ) := N (s n)
  let b (n : ℕ) := K * a n
  have hu (n : ℕ) : NuclearBound (u n) (b n) :=
    nuclearBound_mono (hN (s n)) (mul_le_mul_of_nonneg_left (ha n) hK.le)
  have hbs : Summable b := by
    have h := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
    exact (h.mul_left p.cost).mul_left K
  have hsum_u : Summable u :=
    Summable.of_norm_bounded hbs fun n => opNorm_le_of_nuclearBound (hu n)
  have htel (n : ℕ) : (∑ j ∈ Finset.range n, u j) = p.operator - (s n).operator := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have he : (s n).operator = u n + (s (n + 1)).operator := hEq (s n)
        rw [he]
        abel
  have htotal : (∑' n, u n) = p.operator := by
    have hlim := hsum_u.hasSum.tendsto_sum_nat
    simp_rw [htel] at hlim
    have hlim' : Tendsto (fun n => p.operator - (s n).operator) atTop (𝓝 p.operator) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := p.operator)).sub hlim_s
    exact tendsto_nhds_unique hlim hlim'
  have hub : HasSum u p.operator := htotal ▸ hsum_u.hasSum
  have htotal_b : (∑' n, b n) = (2 * K) * p.cost := by
    dsimp [b, a]
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  simpa only [htotal_b] using nuclearBound_of_hasSum hub hbs hu

/-- Iterating the one-step decomposition yields the finite Pisier estimate. -/
theorem finitePisierEstimate_of_decomposition (h : FinitePisierDecomposition) :
    FinitePisierEstimate := by
  intro E Y _ _ _ _ _ _ hE hY
  obtain ⟨K, hK, hStep⟩ := h E Y hE hY
  refine ⟨2 * K, by positivity, ?_⟩
  intro H _ _ _ _ U V b d hb hd
  let p : FiniteHilbertFactorization E Y := ⟨⟨H⟩, inferInstance, U, V, b, d, hb, hd⟩
  have hp := nuclearBound_iterate_finiteHilbert hK hStep p
  change NuclearBound (V.comp U) ((2 * K) * (b * d)) at hp
  simpa only [mul_assoc] using hp

/-- Proposition 7.3 follows from the uniform one-step decomposition. -/
theorem proposition73_of_finite_pisier_decomposition (h : FinitePisierDecomposition) :
    ScalarPlusNuclear.Proposition73 :=
  proposition73_of_finite_pisier (finitePisierEstimate_of_decomposition h)

end ScalarPlusNuclear.Proofs
