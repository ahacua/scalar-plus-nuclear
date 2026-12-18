import ScalarPlusNuclear.Proofs.CotypeBlocks
import ScalarPlusNuclear.Proofs.FiniteConvexDomination
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Completion

noncomputable section

open Set Topology
open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem summing_homogeneous {S : E →L[ℝ] F} {B : ℝ} (hS : PiTwoBound S B)
    {d : ℕ} (L : Hilb ℝ d →L[ℝ] E) :
    Real.sqrt (∑ i, ‖S (L (unitVec ℝ i))‖ ^ 2) ≤ B * ‖L‖ := by
  by_cases hL : L = 0
  · simp [hL]
  have hpos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  let L' := ‖L‖⁻¹ • L
  have hL' : ‖L'‖ ≤ 1 := by
    change ‖‖L‖⁻¹ • L‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have h := hS.2 d L' hL'
  have Heq (i : Fin d) : ‖S (L' (unitVec ℝ i))‖ = ‖L‖⁻¹ * ‖S (L (unitVec ℝ i))‖ := by
    change ‖S (‖L‖⁻¹ • L (unitVec ℝ i))‖ = _
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  simp only [Heq, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr hpos.le)] at h
  simpa only [mul_comm B ‖L‖] using (inv_mul_le_iff₀ hpos).mp h

private theorem exists_max_weighted_dual {d : ℕ} (x : Fin d → E) (w : Fin d → ℝ) :
    ∃ g : Dual ℝ E, ‖g‖ ≤ 1 ∧ ∀ f : Dual ℝ E, ‖f‖ ≤ 1 →
      (∑ i, w i * ‖f (x i)‖ ^ 2) ≤ ∑ i, w i * ‖g (x i)‖ ^ 2 := by
  let C := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : Dual ℝ E) 1
  let p (f : WeakDual ℝ E) := ∑ i, w i * ‖f (x i)‖ ^ 2
  have hc : Continuous p := continuous_finsetSum _ fun i _ =>
    ((WeakDual.eval_continuous (x i)).norm.pow _).const_mul _
  have hC : IsCompact C := WeakDual.isCompact_closedBall _ _
  have hCn : C.Nonempty := by
    refine ⟨0, ?_⟩
    change WeakDual.toStrongDual (0 : WeakDual ℝ E) ∈ Metric.closedBall (0 : Dual ℝ E) 1
    rw [map_zero]
    exact Metric.mem_closedBall_self zero_le_one
  obtain ⟨f,hf,hmax⟩ := hC.exists_isMaxOn hCn hc.continuousOn
  refine ⟨f.toStrongDual, mem_closedBall_zero_iff.mp hf, fun g hg => ?_⟩
  exact hmax (show StrongDual.toWeakDual g ∈ C from mem_closedBall_zero_iff.mpr hg)

private theorem weighted_summing_domination {S : E →L[ℝ] F} {B : ℝ} (hS : PiTwoBound S B)
    {d : ℕ} (x : Fin d → E) (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ g : Dual ℝ E, ‖g‖ ≤ 1 ∧
      (∑ i, w i * ‖S (x i)‖ ^ 2) ≤ B ^ 2 * ∑ i, w i * ‖g (x i)‖ ^ 2 := by
  obtain ⟨g,hg,hgmax⟩ := exists_max_weighted_dual x w
  let V (f : Dual ℝ E) := ∑ i, w i * ‖f (x i)‖ ^ 2
  let q (i : Fin d) := Real.sqrt (w i)
  let L := gaussianSynthesis (fun i => q i • x i)
  have hbound : ‖L‖ ≤ Real.sqrt (V g) := by
    refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun z => ?_
    obtain ⟨f,hf,hfeq⟩ := exists_dual_vector'' ℝ (L z)
    have hfn : ‖f (L z)‖ = ‖L z‖ := by
      change f (L z) = ‖L z‖ at hfeq
      rw [hfeq, norm_norm]
    have hVf : (∑ i, (q i * ‖f (x i)‖) ^ 2) = V f := by
      simp [V, q, mul_pow, Real.sq_sqrt (hw _)]
    calc
      _ = ‖f (L z)‖ := hfn.symm
      _ ≤ ∑ i, ‖z i‖ * (q i * ‖f (x i)‖) := by
        rw [show L z = ∑ i, z i • (q i • x i) from gaussianSynthesis_apply _ _, map_sum]
        apply norm_sum_le_of_le
        intro i _
        simp only [map_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), q, le_rfl]
      _ ≤ Real.sqrt (∑ i, ‖z i‖ ^ 2) * Real.sqrt (∑ i, (q i * ‖f (x i)‖) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = ‖z‖ * Real.sqrt (V f) := by rw [hVf, EuclideanSpace.norm_eq]
      _ ≤ _ := by
        rw [mul_comm (Real.sqrt (V g))]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hgmax f hf)) (norm_nonneg _)
  have hsum : (∑ i, ‖S (L (unitVec ℝ i))‖ ^ 2) = ∑ i, w i * ‖S (x i)‖ ^ 2 := by
    simp only [L, gaussianSynthesis_unitVec, map_smul, norm_smul, q,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw _)]
  have hn : 0 ≤ V g := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have h := (summing_homogeneous hS L).trans (mul_le_mul_of_nonneg_left hbound hS.1)
  rw [hsum] at h
  have H := (Real.sqrt_le_iff.mp h).2
  rw [mul_pow, Real.sq_sqrt hn] at H
  exact ⟨g,hg,H⟩

abbrev PietschPairing (E : Type) := E × E → ℝ

def dualGram (f : Dual ℝ E) : PietschPairing E := fun p => f p.1 * f p.2

def dualGrams (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (PietschPairing E) :=
  dualGram '' Metric.closedBall (0 : Dual ℝ E) 1

def pietschGramHull (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (PietschPairing E) :=
  closure (convexHull ℝ (dualGrams E))

private def gramBox (E : Type) [NormedAddCommGroup E] : Set (PietschPairing E) :=
  Set.pi Set.univ (fun p : E × E => Icc (-(‖p.1‖ * ‖p.2‖)) (‖p.1‖ * ‖p.2‖))

theorem pietschGramHull_subset (K : Set (PietschPairing E)) (hc : Convex ℝ K) (hcl : IsClosed K)
    (hG : ∀ f : Dual ℝ E, ‖f‖ ≤ 1 → dualGram f ∈ K) : pietschGramHull E ⊆ K :=
  closure_minimal (convexHull_min (by
    rintro _ ⟨f,hf,rfl⟩
    exact hG f (mem_closedBall_zero_iff.mp hf)) hc) hcl

private theorem isCompact_gramBox (E : Type) [NormedAddCommGroup E] : IsCompact (gramBox E) := by
  have h := isCompact_pi_infinite
    (s := fun p : E × E => Icc (-(‖p.1‖ * ‖p.2‖)) (‖p.1‖ * ‖p.2‖))
    (fun _ => isCompact_Icc)
  convert h using 1
  ext q
  simp [gramBox, Set.pi]

theorem pietschGramHull_subset_box : pietschGramHull E ⊆ gramBox E := by
  have hbox : IsCompact (gramBox E) := isCompact_gramBox E
  refine pietschGramHull_subset _ (convex_pi fun _ _ => convex_Icc _ _) hbox.isClosed ?_
  intro f hf p _
  change -(‖p.1‖ * ‖p.2‖) ≤ f p.1 * f p.2 ∧ f p.1 * f p.2 ≤ ‖p.1‖ * ‖p.2‖
  have h (x : E) : |f x| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs, one_mul] using f.le_of_opNorm_le hf x
  exact abs_le.mp (by
    rw [abs_mul]
    exact mul_le_mul (h _) (h _) (abs_nonneg _) (norm_nonneg _))

private theorem gramHull_isCompact : IsCompact (pietschGramHull E) :=
  (isCompact_gramBox E).of_isClosed_subset
    isClosed_closure pietschGramHull_subset_box

theorem isCompact_pietschGramHull : IsCompact (pietschGramHull E) := gramHull_isCompact

private theorem gramHull_nonempty : (pietschGramHull E).Nonempty :=
  ⟨dualGram (0 : Dual ℝ E), subset_closure (subset_convexHull ℝ _
    ⟨_, Metric.mem_closedBall_self zero_le_one,rfl⟩)⟩

private theorem gramHull_approx {S : E →L[ℝ] F} {B : ℝ} (hB : 0 < B) (hS : PiTwoBound S B)
    {d : ℕ} (x : Fin d → E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q ∈ pietschGramHull E, ∀ i, ‖S (x i)‖ ^ 2 / B ^ 2 ≤ q (x i,x i) + δ := by
  let Δ : PietschPairing E →ₗ[ℝ] (Fin d → ℝ) := LinearMap.pi fun i => LinearMap.proj (x i,x i)
  let A := Δ '' dualGrams E
  have hA : Bornology.IsBounded A := by
    let Q := Metric.closedBall (0 : Fin d → ℝ) (∑ i, ‖x i‖ ^ 2)
    have hsub : A ⊆ Q := by
      rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
      apply mem_closedBall_zero_iff.mpr
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)).2 fun i => ?_
      change ‖f (x i) * f (x i)‖ ≤ _
      have hnorm : ‖f (x i)‖ ≤ ‖x i‖ := by
        simpa only [one_mul] using f.le_of_opNorm_le (mem_closedBall_zero_iff.mp hf) (x i)
      rw [norm_mul, ← sq]
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
        (Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact (Metric.isBounded_closedBall : Bornology.IsBounded Q).subset hsub
  obtain ⟨z,hz,hza⟩ := exists_mem_closure_convexHull_ge hA
    (fun i => ‖S (x i)‖ ^ 2 / B ^ 2) (by
      intro w hw
      obtain ⟨g,hg,hwg⟩ := weighted_summing_domination hS x w hw
      refine ⟨Δ (dualGram g), ⟨_,⟨_,mem_closedBall_zero_iff.mpr hg,rfl⟩,rfl⟩, ?_⟩
      simp only [← mul_div_assoc, ← Finset.sum_div]
      rw [div_le_iff₀ (sq_pos_of_pos hB), mul_comm]
      convert hwg using 1
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      change w i * (g (x i) * g (x i)) = w i * ‖g (x i)‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs, sq])
  obtain ⟨y,hy,hyclose⟩ := Metric.mem_closure_iff.mp hz δ hδ
  have hΔ : convexHull ℝ A = Δ '' convexHull ℝ (dualGrams E) :=
    (LinearMap.image_convexHull Δ _).symm
  rw [hΔ] at hy
  obtain ⟨q,hq,rfl⟩ := hy
  refine ⟨q,subset_closure hq,fun i => ?_⟩
  have hi : ‖z i - (Δ q) i‖ < δ := (norm_le_pi_norm (z - Δ q) i).trans_lt
    (by simpa only [dist_eq_norm] using hyclose)
  have he := hza i
  change ‖S (x i)‖ ^ 2 / B ^ 2 ≤ z i at he
  change ‖z i - q (x i,x i)‖ < δ at hi
  linarith [le_abs_self (z i - q (x i,x i)), Real.norm_eq_abs (z i - q (x i,x i))]

theorem exists_dominating_gram {S : E →L[ℝ] F} {B : ℝ} (hB : 0 < B) (hS : PiTwoBound S B) :
    ∃ q ∈ pietschGramHull E, ∀ x, ‖S x‖ ^ 2 ≤ B ^ 2 * q (x,x) := by
  classical
  let I := E × {δ : ℝ // 0 < δ}
  let K (p : I) := {q : pietschGramHull E | ‖S p.1‖ ^ 2 / B ^ 2 ≤ q.val (p.1,p.1) + p.2.val}
  have hKcl (p : I) : IsClosed (K p) :=
    isClosed_le continuous_const (((continuous_apply (p.1,p.1)).comp continuous_subtype_val).add_const _)
  let _ : CompactSpace (pietschGramHull E) := isCompact_iff_compactSpace.mp gramHull_isCompact
  have hfinite (t : Finset I) : (⋂ p ∈ t, K p).Nonempty := by
    let e : Fin t.card ≃ {p // p ∈ t} := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    by_cases ht : t = ∅
    · subst t
      obtain ⟨q,hq⟩ := gramHull_nonempty (E := E)
      exact ⟨⟨q,hq⟩, by simp⟩
    have ht' : t.attach.Nonempty := Finset.attach_nonempty_iff.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
    let δ := t.attach.inf' ht' (fun p => p.val.2.val)
    have hδ : 0 < δ := by
      dsimp [δ]
      rw [Finset.lt_inf'_iff]
      exact fun p _ => p.val.2.prop
    obtain ⟨q,hq,hqδ⟩ := gramHull_approx hB hS (fun i => (e i).val.1) hδ
    refine ⟨⟨q,hq⟩, mem_iInter.mpr fun p => mem_iInter.mpr fun hp => ?_⟩
    have hδp : δ ≤ p.2.val := Finset.inf'_le (fun p => p.val.2.val)
      (Finset.mem_attach t ⟨p,hp⟩)
    have hh := hqδ (e.symm ⟨p,hp⟩)
    simp only [Equiv.apply_symm_apply] at hh
    exact hh.trans (add_le_add le_rfl hδp)
  obtain ⟨q,hq⟩ := CompactSpace.iInter_nonempty hKcl hfinite
  refine ⟨q.val,q.prop,fun x => ?_⟩
  rw [mul_comm, ← div_le_iff₀ (sq_pos_of_pos hB)]
  exact le_of_forall_pos_le_add fun δ hδ => mem_iInter.mp hq (x,⟨δ,hδ⟩)

theorem pietschGram_diag_le {q : PietschPairing E} (hq : q ∈ pietschGramHull E) (x : E) :
    q (x,x) ≤ ‖x‖ ^ 2 := by
  have hx := pietschGramHull_subset_box hq (x,x) (Set.mem_univ _)
  rw [sq]
  exact hx.2

end ScalarPlusNuclear.Proofs
