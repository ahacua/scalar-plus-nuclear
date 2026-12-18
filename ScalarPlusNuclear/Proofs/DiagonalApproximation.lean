import ScalarPlusNuclear.Proofs.ScalarReduction
import ScalarPlusNuclear.Proofs.CutAverages

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem exists_nearest_coordinate {m : ℕ} (J : Hilb ℝ m →ₗᵢ[ℝ] X) (x : X) :
    ∃ y, ‖y‖ ≤ 2 * ‖x‖ ∧ ‖x - J y‖ = Metric.infDist x (Set.range J) := by
  let K := J '' Metric.closedBall (0 : Hilb ℝ m) (2 * ‖x‖)
  have hK : IsCompact K := (isCompact_closedBall _ _).image J.continuous
  have h0 : (0 : X) ∈ K := ⟨0, by simp [Metric.mem_closedBall, dist_self], map_zero _⟩
  obtain ⟨z, ⟨y, hy, rfl⟩, hdist⟩ := hK.exists_infDist_eq_dist ⟨0, h0⟩ x
  have hy' : ‖y‖ ≤ 2 * ‖x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  refine ⟨y, hy', ?_⟩
  rw [← dist_eq_norm, ← hdist]
  refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset (Set.image_subset_range _ _) ⟨0, h0⟩)
  refine (Metric.le_infDist (Set.range_nonempty J)).2 ?_
  rintro _ ⟨v, rfl⟩
  by_cases hv : ‖v‖ ≤ 2 * ‖x‖
  · exact Metric.infDist_le_dist_of_mem ⟨v, by simpa [Metric.mem_closedBall, dist_eq_norm] using hv, rfl⟩
  · have hx : Metric.infDist x K ≤ ‖x‖ := by
      simpa only [dist_zero_right] using Metric.infDist_le_dist_of_mem h0 (x := x)
    have hJv : ‖v‖ ≤ dist x (J v) + ‖x‖ := by
      rw [← J.norm_map, dist_eq_norm, norm_sub_rev]
      simpa only [sub_add_cancel] using norm_add_le (J v - x) x
    linarith

private theorem partial_sq_le {m : ℕ} (s : Fin m → Bool) (x y : Hilb ℝ m)
    (hy : ∀ k, s k = false → y k = 0) :
    Real.sqrt (∑ k, if s k = false then (x k) ^ 2 else 0) ≤ ‖x - y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (x - y)), EuclideanSpace.real_norm_sq_eq]
  apply Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
  by_cases hs : s k = false
  · simp [hs, hy k hs]
  · simp only [ite_eq_right hs]
    exact sq_nonneg _

/-- The graph estimates for coordinate subspaces force a diagonal approximation
on each stage Hilbert space, with the column error bounded by (5K|T|). -/
theorem diagonal_approx_at_stage [CompleteSpace X] (h52 : ScalarPlusNuclear.Corollary52)
    {r : ACRun} (c : Construction r X) (T : X →L[ℝ] X) {n : ℕ} (hn : 0 < n) :
    ∃ a : Fin (2 * n) → ℝ, (∀ i, |a i| ≤ 2 * ‖T‖) ∧
      columnNorm (fun i => ‖T (c.J n (unitVec ℝ i)) - a i • c.J n (unitVec ℝ i)‖) ≤
        5 * c.K * ‖T‖ := by
  classical
  let J : Hilb ℝ (2 * n) →ₗᵢ[ℝ] X :=
    ⟨(c.J n).toLinearMap, fun h => by simpa using c.hilbertSum n hn 0 (c.E n).zero_mem h⟩
  let u := fun i : Fin (2 * n) => J (unitVec ℝ i)
  let b := c.K * ‖T‖
  have hb : 0 ≤ b := by
    dsimp [b, Construction.K, ACRun.B]
    have hM := r.M_ge
    have hκ := r.κ_pos
    have hη := c.η_pos
    positivity
  choose A hA hAr using fun i => exists_nearest_coordinate J (T (u i))
  let v := fun i : Fin (2 * n) => ‖T (u i) - J (A i)‖
  have hv : columnNorm v ≤ b := by
    let I := ContinuousLinearMap.id ℝ (Hilb ℝ (2 * n))
    have hp : GraphPair (c.E n) 0 I := ⟨by omega, le_rfl, ⟨by simp, by simp⟩, by simp [I]⟩
    have h52' := h52 r X c n (2 * n) 0 I hn hp T
    rw [columnNorm]
    simp only [v, hAr]
    simpa only [zero_add, ContinuousLinearMap.comp_id, I] using! h52'
  have hcut (s : Fin (2 * n) → Bool) :
      (∑ k, ∑ i, if s i = true ∧ s k = false then ((A i) k) ^ 2 else 0) ≤ (2 * b) ^ 2 := by
    let σ := {i : Fin (2 * n) // s i = true}
    let d := Fintype.card σ
    let e₀ := (Fintype.equivFin σ).symm
    let e : Fin d ↪ Fin (2 * n) := e₀.toEmbedding.trans (Function.Embedding.subtype _)
    let U : Hilb ℝ d →ₗᵢ[ℝ] Hilb ℝ (2 * n) := LinearIsometry.piLpExtendByZero 2 ℝ ℝ e
    let D := J.toContinuousLinearMap.comp U.toContinuousLinearMap
    let q (i : Fin (2 * n)) := Real.sqrt (∑ k, if s k = false then ((A i) k) ^ 2 else 0)
    have hq_nonneg (i : Fin (2 * n)) :
        0 ≤ ∑ k, if s k = false then ((A i) k) ^ 2 else 0 :=
      Finset.sum_nonneg (fun k _ => by split <;> positivity)
    have hd : d ≤ 2 * n := by simpa [d, σ] using Fintype.card_subtype_le (fun i => s i = true)
    have hD (j : Fin d) : D (unitVec ℝ j) = u (e j) := by
      change J (U (unitVec ℝ j)) = _
      exact congrArg J (LinearIsometry.piLpExtendByZero_apply_single e j (1 : ℝ))
    have hp (j : Fin d) : q (e j) ≤ Metric.infDist (T (u (e j))) (Set.range D) + v (e j) := by
      have hpart : q (e j) ≤ Metric.infDist (J (A (e j))) (Set.range D) := by
        refine (Metric.le_infDist (Set.range_nonempty D)).2 ?_
        rintro _ ⟨h, rfl⟩
        rw [dist_eq_norm]
        change q (e j) ≤ ‖J (A (e j)) - J (U h)‖
        rw [← map_sub, J.norm_map]
        refine partial_sq_le s (A (e j)) (U h) fun k hk => ?_
        apply LinearIsometry.piLpExtendByZero_apply_eq_zero
        rintro ⟨i, rfl⟩
        have hsi : s (e i) = true := (e₀ i).2
        simp [hsi] at hk
      apply hpart.trans
      have hh := Metric.infDist_le_infDist_add_dist (x := J (A (e j)))
        (y := T (u (e j))) (s := Set.range D)
      rw [dist_eq_norm, norm_sub_rev] at hh
      exact hh
    let f (j : Fin d) := Metric.infDist (T (u (e j))) (Set.range D)
    let v' (j : Fin d) := v (e j)
    have hf : columnNorm f ≤ b := by
      by_cases hd₀ : d = 0
      · have hzero : (∑ i : Fin d, f i ^ 2) = 0 :=
          Finset.sum_eq_zero fun i _ => False.elim (by have := i.isLt; omega)
        rw [columnNorm, hzero, Real.sqrt_zero]
        exact hb
      · have hgp : GraphPair (c.E n) 0 U.toContinuousLinearMap :=
          ⟨Nat.pos_of_ne_zero hd₀, hd, ⟨by simp, by simp⟩, U.norm_map⟩
        have h := h52 r X c n d 0 U.toContinuousLinearMap hn hgp T
        simp only [zero_add] at h
        change columnNorm (fun j => Metric.infDist (T (D (unitVec ℝ j))) (Set.range D)) ≤ b at h
        simpa only [hD, f] using h
    have hv' : columnNorm v' ≤ b := by
      apply le_trans _ hv
      apply Real.sqrt_le_sqrt
      change (∑ i, (v (e i)) ^ 2) ≤ ∑ i, (v i) ^ 2
      rw [← Finset.sum_map Finset.univ e (fun i => (v i) ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hq : columnNorm (q ∘ e) ≤ 2 * b := by
      have hmono : columnNorm (q ∘ e) ≤ columnNorm (f + v') :=
        columnNorm_mono (fun _ => Real.sqrt_nonneg _) hp
      linarith [columnNorm_add_le f v']
    have hsum :
        (∑ j : Fin d, (q (e j)) ^ 2) =
          ∑ k, ∑ i, if s i = true ∧ s k = false then ((A i) k) ^ 2 else 0 := by
      have hs₁ : (∑ j : Fin d, (q (e j)) ^ 2) = ∑ j : σ, (q j.val) ^ 2 :=
        Equiv.sum_comp e₀ (fun j : σ => (q j.val) ^ 2)
      rw [hs₁, Finset.sum_comm]
      simp_rw [q, Real.sq_sqrt (hq_nonneg _)]
      calc
        _ = ∑ i with s i = true, ∑ k, if s k = false then ((A i) k) ^ 2 else 0 :=
          (Finset.sum_subtype _ (by simp) _).symm
        _ = ∑ i, if s i = true then (∑ k, if s k = false then ((A i) k) ^ 2 else 0) else 0 :=
          Finset.sum_filter _ _
        _ = _ := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases h : s i = true <;> simp [h]
    exact hsum ▸ ((Real.sqrt_le_iff).mp hq).2
  have hoff := off_diagonal_le_four_mul_cut_bound (fun k i => ((A i) k) ^ 2) hcut
  let a (i : Fin (2 * n)) := A i i
  let v' (i : Fin (2 * n)) := ‖A i - a i • unitVec ℝ i‖
  have hv' : columnNorm v' ≤ 4 * b := by
    have hs (i : Fin (2 * n)) : v' i ^ 2 = ∑ k, if i = k then 0 else ((A i) k) ^ 2 := by
      dsimp only [v']
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      change ((A i) k - a i * (unitVec ℝ i) k) ^ 2 = _
      by_cases hk : i = k
      · subst k
        simp [a, unitVec, EuclideanSpace.single]
      · simp [a, hk, unitVec, EuclideanSpace.single]
    unfold columnNorm
    simp_rw [hs]
    rw [Finset.sum_comm]
    exact (Real.sqrt_le_iff).2 ⟨by positivity, by linarith only [hoff]⟩
  refine ⟨a, fun i => ?_, ?_⟩
  · have hau : |a i| ≤ ‖A i‖ := by simpa only [a, Real.norm_eq_abs] using PiLp.norm_apply_le (A i) i
    have hui : ‖u i‖ = 1 := by simp [u, unitVec, EuclideanSpace.single]
    exact hau.trans ((hA i).trans (by linarith [(T.le_opNorm (u i)).trans_eq (by rw [hui, mul_one])]))
  · let w (i : Fin (2 * n)) := ‖T (u i) - a i • u i‖
    have hmono : columnNorm w ≤ columnNorm (v + v') := by
      refine columnNorm_mono (fun _ => norm_nonneg _) fun i => ?_
      change ‖T (u i) - a i • u i‖ ≤ ‖T (u i) - J (A i)‖ + ‖A i - a i • unitVec ℝ i‖
      rw [← J.norm_map (A i - a i • unitVec ℝ i), map_sub, map_smul]
      simpa only [← dist_eq_norm] using dist_triangle (T (u i)) (J (A i)) (a i • u i)
    change columnNorm w ≤ _
    dsimp only [b] at hv hv'
    linarith [columnNorm_add_le v v']

end ScalarPlusNuclear.Proofs
