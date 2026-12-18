import ScalarPlusNuclear.Proofs.DiagonalApproximation
import ScalarPlusNuclear.Proofs.PairGeometry
import ScalarPlusNuclear.Proofs.ShiftAverages
import ScalarPlusNuclear.Proofs.SummingReduction

noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- Corollary 5.2 implies the scalar estimate of Lemma 6.1, by testing
coordinate cuts and cyclic pairings of the two halves. -/
theorem lemma61_of_corollary52 (h52 : ScalarPlusNuclear.Corollary52) : ScalarPlusNuclear.Lemma61 := by
  intro r X _ _ _ c T n hn
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a, ha, hdiag⟩ := diagonal_approx_at_stage h52 c T hn
  let J : Hilb ℝ (2 * n) →ₗᵢ[ℝ] X :=
    ⟨(c.J n).toLinearMap, fun h => by simpa using c.hilbertSum n hn 0 (c.E n).zero_mem h⟩
  let u (i : Fin (2 * n)) := J (unitVec ℝ i)
  let v (i : Fin (2 * n)) := ‖T (u i) - a i • u i‖
  let b := c.K * ‖T‖
  have hb : 0 ≤ b := by
    dsimp [b, Construction.K, ACRun.B]
    have hM := r.M_ge
    have hκ := r.κ_pos
    have hη := c.η_pos
    positivity
  have hv : columnNorm v ≤ 5 * b := by
    simpa [v, u, J, b, mul_assoc] using hdiag
  let e := finCongr (show n + n = 2 * n by omega)
  let l : Fin n ↪ Fin (2 * n) := (Fin.castAddEmb n).trans e.toEmbedding
  let k : Fin n ↪ Fin (2 * n) := (Fin.natAddEmb n).trans e.toEmbedding
  have hsplit (f : Fin (2 * n) → ℝ) : (∑ i, f (l i)) + (∑ i, f (k i)) = ∑ i, f i := by
    exact (Fin.sum_univ_add (fun i => f (e i))).symm.trans (Equiv.sum_comp e f)
  have hlk (i j : Fin n) : l i ≠ k j := by
    intro hij
    have h := congrArg Fin.val (e.injective hij)
    change i.val = n + j.val at h
    have := i.isLt
    omega
  have hgraph (U : Hilb ℝ n →ₗᵢ[ℝ] Hilb ℝ (2 * n)) :
      columnNorm (fun i => Metric.infDist (T (J (U (unitVec ℝ i))))
        (Set.range (J.comp U))) ≤ b := by
    have h : GraphPair (c.E n) 0 U.toContinuousLinearMap :=
      ⟨hn, by omega, ⟨by simp, by simp⟩, U.norm_map⟩
    unfold columnNorm
    simpa only [zero_add] using! h52 r X c n n 0 U.toContinuousLinearMap hn h T
  have hpair (s : Fin n) : (∑ i, (a (l i) - a (k (i + s))) ^ 2) ≤ (12 * b) ^ 2 := by
    let ks := (Equiv.addRight s).toEmbedding.trans k
    have hsum :
        (∑ i : Fin n, ((v (l i)) ^ 2 + (v (ks i)) ^ 2)) = ∑ i : Fin (2 * n), (v i) ^ 2 := by
      rw [Finset.sum_add_distrib]
      have hs : (∑ i, (v (ks i)) ^ 2) = ∑ i, (v (k i)) ^ 2 :=
        Equiv.sum_comp (Equiv.addRight s) (fun i => (v (k i)) ^ 2)
      rw [hs]
      exact hsplit (fun i => (v i) ^ 2)
    have hh : (∑ i : Fin n, ((v (l i)) ^ 2 + (v (ks i)) ^ 2)) ≤ (5 * b) ^ 2 := by
      rw [hsum]
      exact ((Real.sqrt_le_iff).mp hv).2
    have ht := squared_differences_of_pairs J T a l ks (fun i j => hlk i (j + s)) hgraph hh
      (show 0 ≤ 5 * b by positivity)
    change (∑ i, (a (l i) - a (k (i + s))) ^ 2) ≤ _ at ht
    convert ht using 1
    ring
  obtain ⟨μ, hμ, hvar⟩ := exists_center_of_shift_bounds hn (a ∘ l) (a ∘ k)
    (fun i => ha (l i)) (fun i => ha (k i)) hpair
  let δ (i : Fin (2 * n)) := |a i - μ|
  have hδ : columnNorm δ ≤ 12 * b := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simp only [δ, sq_abs]
    change (∑ i, (a (l i) - μ) ^ 2) + (∑ i, (a (k i) - μ) ^ 2) ≤ _ at hvar
    rwa [hsplit (fun i => (a i - μ) ^ 2)] at hvar
  let w (i : Fin (2 * n)) := ‖(T - μ • ContinuousLinearMap.id ℝ X) (u i)‖
  have hmono : columnNorm w ≤ columnNorm (v + δ) := by
    refine columnNorm_mono (fun _ => norm_nonneg _) ?_
    intro i
    have hnorm : ‖u i‖ = 1 := by simp [u, unitVec, EuclideanSpace.single]
    have hcomp : (T - μ • ContinuousLinearMap.id ℝ X) (u i) =
        (T (u i) - a i • u i) + (a i - μ) • u i := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_smul]
      abel
    change ‖(T - μ • ContinuousLinearMap.id ℝ X) (u i)‖ ≤ v i + δ i
    rw [hcomp]
    simpa only [v, δ, norm_smul, hnorm, mul_one, Real.norm_eq_abs] using
      norm_add_le (T (u i) - a i • u i) ((a i - μ) • u i)
  refine ⟨μ, hμ, ?_⟩
  change columnNorm w ≤ _
  dsimp only [b] at hv hδ
  linarith [columnNorm_add_le v δ]

theorem proposition62_of_corollary52 (h52 : ScalarPlusNuclear.Corollary52) :
    ScalarPlusNuclear.Proposition62 :=
  proposition62_of_scalar_and_graph_bounds (lemma61_of_corollary52 h52) h52

theorem lemma72_of_corollary52 (h52 : ScalarPlusNuclear.Corollary52) :
    ScalarPlusNuclear.Lemma72 :=
  lemma72_of_proposition62 (proposition62_of_corollary52 h52)

end ScalarPlusNuclear.Proofs
