import ScalarPlusNuclear.Construction

noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

def columnNorm {d : ℕ} (f : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, f i ^ 2)

private theorem columnNorm_eq {d : ℕ} (f : Fin d → ℝ) :
    columnNorm f = ‖(WithLp.toLp 2 f : Hilb ℝ d)‖ := by
  unfold columnNorm
  rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 f : Hilb ℝ d)]
  exact Real.sqrt_sq (norm_nonneg _)

theorem columnNorm_mono {d : ℕ} {f g : Fin d → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    columnNorm f ≤ columnNorm g := by
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    (sq_le_sq₀ (hf i) ((hf i).trans (hfg i))).2 (hfg i))

theorem columnNorm_add_le {d : ℕ} (f g : Fin d → ℝ) :
    columnNorm (f + g) ≤ columnNorm f + columnNorm g := by
  simp only [columnNorm_eq]
  exact norm_add_le (WithLp.toLp 2 f : Hilb ℝ d) (WithLp.toLp 2 g : Hilb ℝ d)

private theorem columnNorm_mul {d : ℕ} (t : ℝ) (ht : 0 ≤ t) (f : Fin d → ℝ) :
    columnNorm (t • f) = t * columnNorm f := by
  simp only [columnNorm_eq]
  exact (norm_smul t (WithLp.toLp (2 : ENNReal) f : Hilb ℝ d)).trans
    (congrArg (· * _) (Real.norm_of_nonneg ht))

private theorem sum_sq_embedding_le {d m : ℕ} (e : Fin d ↪ Fin m) (f : Fin m → ℝ) :
    ∑ i, (f (e i)) ^ 2 ≤ ∑ i, (f i) ^ 2 := by
  rw [← Finset.sum_map Finset.univ e (fun i => (f i) ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _

private theorem extendByZero_value {d m : ℕ} (e : Fin d ↪ Fin m) (x : Hilb ℝ d)
    (i : Fin d) : (LinearIsometry.piLpExtendByZero 2 ℝ ℝ e x) (e i) = x i := by
  change Function.extend e (WithLp.ofLp x) 0 (e i) = _
  exact e.injective.extend_apply ..

private theorem norm_le_of_disjoint_embeddings {d m : ℕ} (e₁ e₂ : Fin d ↪ Fin m)
    (he : ∀ i, e₁ i ∉ Set.range e₂) (h₁ h₂ : Hilb ℝ d) :
    ‖h₁‖ ≤ ‖LinearIsometry.piLpExtendByZero 2 ℝ ℝ e₁ h₁ -
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ e₂ h₂‖ := by
  let x := LinearIsometry.piLpExtendByZero 2 ℝ ℝ e₁ h₁ -
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ e₂ h₂
  have hx : ∀ i, x (e₁ i) = h₁ i := by
    intro i
    change (LinearIsometry.piLpExtendByZero 2 ℝ ℝ e₁ h₁) (e₁ i) -
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ e₂ h₂) (e₁ i) = _
    rw [extendByZero_value, LinearIsometry.piLpExtendByZero_apply_eq_zero (he i), sub_zero]
  change ‖h₁‖ ≤ ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simpa only [hx] using sum_sq_embedding_le e₁ (WithLp.ofLp x)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem norm_le_infDistances {d : ℕ} (D₁ D₂ : Hilb ℝ d →L[ℝ] X)
    (hsep : ∀ h₁ h₂, ‖D₁ h₁‖ ≤ 2 * ‖D₁ h₁ - D₂ h₂‖) (x : X) :
    ‖x‖ ≤ 3 * Metric.infDist x (Set.range D₁) + 2 * Metric.infDist x (Set.range D₂) := by
  let a := Metric.infDist x (Set.range D₁)
  let b := Metric.infDist x (Set.range D₂)
  have hdist (h₁ h₂ : Hilb ℝ d) : ‖x‖ ≤ 3 * dist x (D₁ h₁) + 2 * dist x (D₂ h₂) := by
    have h₁' : ‖x‖ ≤ ‖x - D₁ h₁‖ + ‖D₁ h₁‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - D₁ h₁) (D₁ h₁)
    have h₂' : ‖D₁ h₁ - D₂ h₂‖ ≤ ‖x - D₁ h₁‖ + ‖x - D₂ h₂‖ := by
      simpa only [← dist_eq_norm] using dist_triangle_left (D₁ h₁) (D₂ h₂) x
    rw [dist_eq_norm, dist_eq_norm]
    linarith [hsep h₁ h₂]
  have hfirst (h₂ : Hilb ℝ d) : (‖x‖ - 2 * dist x (D₂ h₂)) / 3 ≤ a := by
    refine (Metric.le_infDist (Set.range_nonempty D₁)).2 ?_
    rintro _ ⟨h₁, rfl⟩
    linarith [hdist h₁ h₂]
  have hsecond : (‖x‖ - 3 * a) / 2 ≤ b := by
    refine (Metric.le_infDist (Set.range_nonempty D₂)).2 ?_
    rintro _ ⟨h₂, rfl⟩
    linarith [hfirst h₂]
  change ‖x‖ ≤ 3 * a + 2 * b
  linarith

private theorem shifted_graph_distance {d : ℕ} (L B : Hilb ℝ d →L[ℝ] X)
    (T : X →L[ℝ] X) (a : ℝ) (u : Hilb ℝ d) :
    let S := T - a • ContinuousLinearMap.id ℝ X
    let D := L + B
    Metric.infDist (S (L u)) (Set.range D) ≤
      Metric.infDist (T (D u)) (Set.range D) + ‖S (B u)‖ := by
  dsimp only
  let S := T - a • ContinuousLinearMap.id ℝ X
  let D := L + B
  let x := S (L u)
  change Metric.infDist x (Set.range D) ≤ Metric.infDist (T (D u)) (Set.range D) + ‖S (B u)‖
  have h : Metric.infDist x (Set.range D) - ‖S (B u)‖ ≤ Metric.infDist (T (D u)) (Set.range D) := by
    refine (Metric.le_infDist (Set.range_nonempty D)).2 ?_
    rintro z ⟨v, rfl⟩
    have hs : x - D (v - a • u) = (T (D u) - D v) - S (B u) := by
      simp only [x, D, S, map_sub, map_smul, add_apply,
        sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_add, smul_add]
      abel
    have h₁ := Metric.infDist_le_dist_of_mem (Set.mem_range_self (v - a • u) (f := D))
      (x := x)
    rw [dist_eq_norm, hs] at h₁
    rw [dist_eq_norm]
    linarith [norm_sub_le (T (D u) - D v) (S (B u))]
  linarith

/-- The scalar estimate on a Hilbert summand controls all contractions into the same stage. -/
theorem summing_bound_at_stage [CompleteSpace X] (h52 : ScalarPlusNuclear.Corollary52)
    {r : ACRun} (c : Construction r X) (T : X →L[ℝ] X) {n : ℕ} (hn : 0 < n)
    {a : ℝ}
    (ha : Real.sqrt (∑ i : Fin (2 * n), ‖(T - a • ContinuousLinearMap.id ℝ X)
      (c.J n (unitVec ℝ i))‖ ^ 2) ≤ 17 * c.K * ‖T‖)
    {d : ℕ} (hd : d ≤ n) (L : Hilb ℝ d →L[ℝ] X) (hL : IsContractionInto (c.E n) L) :
    Real.sqrt (∑ i : Fin d, ‖(T - a • ContinuousLinearMap.id ℝ X) (L (unitVec ℝ i))‖ ^ 2) ≤
      90 * c.K * ‖T‖ := by
  have hK : 0 ≤ c.K := by
    unfold Construction.K ACRun.B
    have hM := r.M_ge
    have hκ := r.κ_pos
    have hη := c.η_pos
    positivity
  by_cases hd₀ : d = 0
  · subst d
    simp
    positivity
  let e₁ : Fin d ↪ Fin (2 * n) := Fin.castLEEmb (by omega)
  let e₂ : Fin d ↪ Fin (2 * n) :=
    ⟨fun i => ⟨i.val + n, by have := i.isLt; omega⟩,
      fun i j h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
  let U (e : Fin d ↪ Fin (2 * n)) := LinearIsometry.piLpExtendByZero 2 ℝ ℝ e
  let B (e : Fin d ↪ Fin (2 * n)) := (c.J n).comp (U e).toContinuousLinearMap
  let D (e : Fin d ↪ Fin (2 * n)) := L + B e
  let S := T - a • ContinuousLinearMap.id ℝ X
  let x := fun i : Fin d => S (L (unitVec ℝ i))
  let δ (e : Fin d ↪ Fin (2 * n)) := fun i : Fin d => Metric.infDist (x i) (Set.range (D e))
  have hsep (h₁ h₂ : Hilb ℝ d) : ‖D e₁ h₁‖ ≤ 2 * ‖D e₁ h₁ - D e₂ h₂‖ := by
    have he (i : Fin d) : e₁ i ∉ Set.range e₂ := by
      rintro ⟨j, hj⟩
      have hj' : j.val + n = i.val := congrArg Fin.val hj
      have hi := i.isLt
      omega
    have hUd := norm_le_of_disjoint_embeddings e₁ e₂ he h₁ h₂
    have hloc : D e₁ h₁ - D e₂ h₂ = L (h₁ - h₂) + c.J n (U e₁ h₁ - U e₂ h₂) := by
      simp only [D, B, add_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, map_sub]
      abel
    rw [hloc, c.hilbertSum n hn _ (hL.2 _)]
    change ‖L h₁ + c.J n (U e₁ h₁)‖ ≤ 2 * (‖L (h₁ - h₂)‖ + ‖U e₁ h₁ - U e₂ h₂‖)
    rw [c.hilbertSum n hn _ (hL.2 _), (U e₁).norm_map]
    have hcon : ‖L h₁‖ ≤ ‖h₁‖ :=
      (L.le_opNorm h₁).trans (by simpa using mul_le_mul_of_nonneg_right hL.1 (norm_nonneg h₁))
    linarith [norm_nonneg (L (h₁ - h₂))]
  have hδ (e : Fin d ↪ Fin (2 * n)) : columnNorm (δ e) ≤ 18 * c.K * ‖T‖ := by
    have hg : GraphPair (c.E n) L (U e).toContinuousLinearMap :=
      ⟨Nat.pos_of_ne_zero hd₀, by omega, hL, (U e).norm_map⟩
    let p (i : Fin d) := Metric.infDist (T (D e (unitVec ℝ i))) (Set.range (D e))
    let q (i : Fin d) := ‖S (B e (unitVec ℝ i))‖
    have hp : columnNorm p ≤ c.K * ‖T‖ := h52 r X c n d L (U e).toContinuousLinearMap hn hg T
    have hq : columnNorm q ≤ 17 * c.K * ‖T‖ := by
      have he (i : Fin d) : U e (unitVec ℝ i) = unitVec ℝ (e i) :=
        LinearIsometry.piLpExtendByZero_apply_single e i 1
      apply le_trans _ ha
      apply Real.sqrt_le_sqrt
      simpa only [q, B, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, he]
        using sum_sq_embedding_le e (fun i : Fin (2 * n) => ‖S (c.J n (unitVec ℝ i))‖)
    have hmono : columnNorm (δ e) ≤ columnNorm (p + q) :=
      columnNorm_mono (fun _ => Metric.infDist_nonneg)
        (fun i => shifted_graph_distance L (B e) T a (unitVec ℝ i))
    linarith [columnNorm_add_le p q]
  have hfinal : columnNorm (fun i => ‖x i‖) ≤ columnNorm ((3 : ℝ) • δ e₁ + (2 : ℝ) • δ e₂) :=
    columnNorm_mono (fun _ => norm_nonneg _) (fun i => norm_le_infDistances _ _ hsep (x i))
  change columnNorm (fun i => ‖x i‖) ≤ _
  have := columnNorm_add_le ((3 : ℝ) • δ e₁) ((2 : ℝ) • δ e₂)
  rw [columnNorm_mul 3 (by norm_num), columnNorm_mul 2 (by norm_num)] at this
  linarith [hδ e₁, hδ e₂]

end ScalarPlusNuclear.Proofs
