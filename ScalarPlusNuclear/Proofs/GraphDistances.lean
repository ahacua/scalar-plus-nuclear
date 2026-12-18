import ScalarPlusNuclear.Proofs.BranchEstimates

noncomputable section

open Metric
namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem distance_from_trace {d : ℕ} (D : Hilb ℝ d →L[ℝ] X)
    (T : X →L[ℝ] X) (K : ℝ)
    (ht : ∀ F : X →L[ℝ] Hilb ℝ d, CoordinateBound F → F.comp D = 0 → TraceBound D T F K) :
    Real.sqrt (∑ a : Fin d, infDist (T (D (unitVec ℝ a))) (Set.range D) ^ 2) ≤ K * ‖T‖ := by
  let G := LinearMap.range D.toLinearMap
  have : FiniteDimensional ℝ G := by dsimp [G]; infer_instance
  have : IsClosed (G : Set X) := G.closed_of_finiteDimensional
  let Q : X →L[ℝ] X ⧸ G := G.mkQL
  have hQ : ‖Q‖ ≤ 1 := Q.opNorm_le_bound zero_le_one fun x =>
    (Submodule.Quotient.norm_mk_le G x).trans_eq (one_mul _).symm
  have hnorm (x : X) : ‖Q x‖ = infDist x (Set.range D) :=
    QuotientAddGroup.norm_mk x
  obtain ⟨F, hF, htest⟩ := exists_coordinate_test
    (fun a : Fin d => Q (T (D (unitVec ℝ a))))
  have hbound : CoordinateBound (F.comp Q) := by
    refine (Finset.sum_le_sum fun a _ => ?_).trans hF
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← ContinuousLinearMap.comp_assoc]
    exact (((EuclideanSpace.proj a).comp F).opNorm_comp_le Q).trans
      (mul_le_of_le_one_right (norm_nonneg _) hQ)
  have hkill : (F.comp Q).comp D = 0 := by
    ext x
    have hz : Q (D x) = 0 := (Submodule.Quotient.mk_eq_zero G).mpr ⟨x, rfl⟩
    simp [hz]
  have h := ht (F.comp Q) hbound hkill
  rw [TraceBound, trace_eq_sum_coordinates] at h
  change |∑ a : Fin d, F (Q (T (D (unitVec ℝ a)))) a| ≤ K * ‖T‖ at h
  rw [htest] at h
  simpa only [hnorm, abs_of_nonneg (Real.sqrt_nonneg _)] using h

private theorem infDist_range_le_norm {d : ℕ} (D : Hilb ℝ d →L[ℝ] X) (x : X) :
    infDist x (Set.range D) ≤ ‖x‖ := by
  rw [← dist_zero_right]
  apply infDist_le_dist_of_mem
  exact ⟨0, map_zero _⟩

private theorem graphDist_compare {d : ℕ} (D D' : Hilb ℝ d →L[ℝ] X)
    (hD' : ∀ h, ‖h‖ ≤ ‖D' h‖) (x x' : X) :
    infDist x (Set.range D) ≤
      infDist x' (Set.range D') + ‖x - x'‖ + ‖D - D'‖ * (2 * ‖x'‖) := by
  have hδ : 0 < 1 + ‖D - D'‖ := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (1 + ‖D - D'‖)
  have hδpos : 0 < δ := div_pos hε hδ
  obtain ⟨_, ⟨h,rfl⟩, hnear⟩ := (infDist_lt_iff
    (show (Set.range D').Nonempty from ⟨D' 0, 0, rfl⟩)).mp
      (lt_add_of_pos_right (infDist x' (Set.range D')) hδpos)
  rw [dist_eq_norm] at hnear
  have hhl : ‖h‖ ≤ 2 * ‖x'‖ + δ := by
    have H := norm_sub_le x' (x' - D' h)
    rw [sub_sub_cancel] at H
    linarith [hD' h, infDist_range_le_norm D' x']
  have h1 := norm_sub_le (x - D' h) (D h - D' h)
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := norm_sub_le (x - x') (D' h - x')
  rw [sub_sub_sub_cancel_right, norm_sub_rev (D' h)] at h2
  have h3 : ‖D h - D' h‖ ≤ ‖D - D'‖ * (2 * ‖x'‖ + δ) := by
    have H := (D - D').le_opNorm h
    change ‖D h - D' h‖ ≤ _ at H
    exact H.trans (mul_le_mul_of_nonneg_left hhl (norm_nonneg _))
  have h4 : δ * (1 + ‖D - D'‖) = ε := div_mul_cancel₀ _ hδ.ne'
  have h5 := infDist_le_dist_of_mem (show D h ∈ Set.range D from ⟨h,rfl⟩)
    (x := x)
  rw [dist_eq_norm] at h5
  nlinarith

private theorem unitVec_norm {d : ℕ} (a : Fin d) : ‖unitVec ℝ a‖ = 1 := by
  simp [unitVec]

private theorem graph_bounds {r : ACRun} (c : Construction r X) {n d : ℕ} (hn : 0 < n)
    {L : Hilb ℝ d →L[ℝ] X} {U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)}
    (hG : GraphPair (c.E n) L U) :
    let D := L + (c.J n).comp U
    ‖D‖ ≤ 2 ∧ ∀ h, ‖h‖ ≤ ‖D h‖ := by
  dsimp only
  have hnorm (h : Hilb ℝ d) : ‖(L + (c.J n).comp U) h‖ = ‖L h‖ + ‖h‖ := by
    change ‖L h + c.J n (U h)‖ = _
    rw [c.hilbertSum n hn _ (hG.2.2.1.2 h), hG.2.2.2]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h => ?_, fun h => ?_⟩
  · rw [hnorm]
    linarith [L.le_of_opNorm_le hG.2.2.1.1 h]
  · rw [hnorm]
    exact le_add_of_nonneg_left (norm_nonneg _)

private theorem graph_dist_bound {d : ℕ} (D : Hilb ℝ d →L[ℝ] X) (hD : ‖D‖ ≤ 2)
    (T : X →L[ℝ] X) (i : Fin d) :
    infDist (T (D (unitVec ℝ i))) (Set.range D) ≤ 2 * ‖T‖ := by
  refine (infDist_range_le_norm _ _).trans ((T.le_opNorm _).trans ?_)
  have h := D.le_of_opNorm_le hD (unitVec ℝ i)
  rw [unitVec_norm, mul_one] at h
  simpa only [mul_comm (‖T‖) (2 : ℝ)] using mul_le_mul_of_nonneg_left h (norm_nonneg T)

theorem corollary52_of_lemma51 (h51 : ScalarPlusNuclear.Lemma51) :
    ScalarPlusNuclear.Corollary52 := by
  intro r X _ _ _ c n d L U hn hG T
  let D := L + (c.J n).comp U
  change Real.sqrt (∑ a : Fin d, infDist (T (D (unitVec ℝ a))) (Set.range D) ^ 2) ≤ _
  have hK : 0 ≤ c.K := by
    unfold Construction.K ACRun.B
    have := r.M_ge
    have := r.κ_pos
    have := c.η_pos
    positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hK (norm_nonneg _), le_of_forall_pos_le_add fun ε hε => ?_⟩
  let B := 1 + 40 * (d : ℝ) * ‖T‖ ^ 2
  have hB : 0 < B := by unfold B; positivity
  let δ := ε / B
  have hδ : 0 < δ := div_pos hε hB
  obtain ⟨k, L', U', hk, hL', hU'⟩ := (c.lists n hn).2.1 d L U hG δ hδ
  let D' := L' + (c.J n).comp U'
  have hG' : GraphPair (c.E n) L' U' := by
    have H := (c.lists n hn).1 k
    rw [hk] at H
    exact H
  have htrace := (h51 r X c n k hn).1
  have hlisted : ∀ F : X →L[ℝ] Hilb ℝ d, CoordinateBound F →
      F.comp D' = 0 → TraceBound D' T F c.K := by
    rw [hk] at htrace
    exact htrace rfl T
  have hsum := (Real.sqrt_le_iff.mp (distance_from_trace D' T c.K hlisted)).2
  have hJ : ‖c.J n‖ ≤ 1 := (c.J n).opNorm_le_bound zero_le_one fun h => by
    simpa using (c.hilbertSum n hn 0 (c.E n).zero_mem h).le
  have hDdif : ‖D - D'‖ ≤ 2 * δ := by
    have heq : D - D' = (L - L') + (c.J n).comp (U - U') := by
      ext x
      change L x + c.J n (U x) - (L' x + c.J n (U' x)) =
        L x - L' x + c.J n (U x - U' x)
      rw [map_sub]
      abel
    rw [heq]
    have h := ((c.J n).opNorm_comp_le (U - U')).trans
      (mul_le_of_le_one_left (norm_nonneg _) hJ)
    linarith [norm_add_le (L - L') ((c.J n).comp (U - U'))]
  have hD := (graph_bounds c hn hG).1
  obtain ⟨hD'norm, hD'lower⟩ := graph_bounds c hn hG'
  let t := ‖T‖
  let distD (a : Fin d) := infDist (T (D (unitVec ℝ a))) (Set.range D)
  let distD' (a : Fin d) := infDist (T (D' (unitVec ℝ a))) (Set.range D')
  have hcomp (a : Fin d) : distD a ≤ distD' a + 10 * t * δ := by
    let e := unitVec ℝ a
    have hcol : ‖T (D e) - T (D' e)‖ ≤ t * ‖D - D'‖ := by
      rw [← map_sub]
      apply (T.le_opNorm _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [sub_apply, e, unitVec_norm, mul_one] using
        (D - D').le_opNorm e
    have hz' : ‖T (D' e)‖ ≤ 2 * t := by
      refine (T.le_opNorm _).trans ?_
      have h := D'.le_of_opNorm_le hD'norm e
      have he : ‖e‖ = 1 := unitVec_norm a
      rw [he, mul_one] at h
      simpa only [t, mul_comm (‖T‖) (2 : ℝ)] using
        mul_le_mul_of_nonneg_left h (norm_nonneg T)
    have hlast := mul_le_mul (show ‖D - D'‖ ≤ 2 * δ from hDdif)
      (show 2 * ‖T (D' e)‖ ≤ 4 * t by linarith) (by positivity) (by positivity)
    have hcol' := hcol.trans (mul_le_mul_of_nonneg_left hDdif (norm_nonneg T))
    have h := graphDist_compare D D' hD'lower (T (D e)) (T (D' e))
    change distD a ≤ distD' a + _ + _ at h
    nlinarith
  have hsq (a : Fin d) : distD a ^ 2 ≤ distD' a ^ 2 + 40 * t ^ 2 * δ := by
    have ha : 0 ≤ distD a := infDist_nonneg
    have ha' : 0 ≤ distD' a := infDist_nonneg
    have hsum_upper : distD a + distD' a ≤ 4 * t := by
      linarith [graph_dist_bound D hD T a, graph_dist_bound D' hD'norm T a]
    have hgap : distD a - distD' a ≤ 10 * t * δ := by linarith [hcomp a]
    have hmul := mul_le_mul hgap hsum_upper (add_nonneg ha ha') (by positivity)
    nlinarith
  have heps : 40 * (d : ℝ) * t ^ 2 * δ ≤ ε := by
    have heq : δ * B = ε := div_mul_cancel₀ _ hB.ne'
    dsimp only [B, t] at heq ⊢
    nlinarith
  change ∑ a : Fin d, distD a ^ 2 ≤ _
  calc
    (∑ a : Fin d, distD a ^ 2) ≤ ∑ a : Fin d, (distD' a ^ 2 + 40 * t ^ 2 * δ) :=
      Finset.sum_le_sum fun a _ => hsq a
    _ = (∑ a : Fin d, distD' a ^ 2) + 40 * (d : ℝ) * t ^ 2 * δ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    _ ≤ (c.K * ‖T‖) ^ 2 + ε := add_le_add hsum heps

end ScalarPlusNuclear.Proofs