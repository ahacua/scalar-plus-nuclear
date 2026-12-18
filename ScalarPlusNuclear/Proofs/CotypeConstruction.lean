import ScalarPlusNuclear.Proofs.CotypeBlocks
import ScalarPlusNuclear.Proofs.LiftingSchedule
import ScalarPlusNuclear.Proofs.BranchEstimates
import ScalarPlusNuclear.Proofs.TraceReduction
import ScalarPlusNuclear.Proofs.StageDensity

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ACRun}

private def repeatStage (i k m s : ℕ) := i + k + m + 1 + s

private theorem repeatStage_scheduled {i k m : ℕ} (hi : 0 < i) (s : ℕ) :
    Scheduled (repeatStage i k m s) i k := ⟨hi, by unfold repeatStage; omega, by unfold repeatStage; omega⟩

private theorem repeatIndices_increasing (c : Construction r X) {i k m : ℕ} (hi : 0 < i) :
    StrictMono (fun s => c.idx (repeatStage i k m s) i k) := by
  intro t s hts
  apply c.ordered _ _ _ _ _ _ (repeatStage_scheduled hi t) (repeatStage_scheduled hi s)
  left
  exact Nat.add_lt_add_left hts _

private theorem stage_le_entry_domain (c : Construction r X)
    {m n i k : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hs : Scheduled n i k) :
    c.E m ≤ c.P n i k := by
  have hn := hs.1.trans_le hs.2.1
  apply (construction_stage_le c hm hmn).trans
  rw [← constructionChain_before_hilbert c hn, ← constructionChain_before_quotient c hs]
  exact constructionChain_monotone c (Nat.le_add_right _ _)

private theorem gaussian_frame_limit (r : ACRun) {d : ℕ} (u : ℕ → ℕ)
    (hu : StrictMono u) (hd : ∀ s, r.dim (u s) = d) (x : Fin d → X) :
    Tendsto (fun s => (cast (congrArg ACBlock (hd s)) (r.block (u s))).rowAverage
      (fun g => ‖gaussianSynthesis x g‖)) atTop (𝓝 (gaussianMean x)) := by
  have h := synthesis_gaussian_test x
  exact r.valid.2.2 d u hu hd _ h.1 h.2

private theorem admissible_cast_dim {d d' : ℕ} (h : d' = d) (b : ACBlock d')
    {κ : ℝ} (hb : b.admissible κ) : (cast (congrArg ACBlock h) b).admissible κ := by
  subst d
  exact hb

private theorem reindex_lift {d d' : ℕ} (h : d' = d) (b : ACBlock d') {B : ℝ}
    (hl : ∀ F : X →L[ℝ] Hilb ℝ d', CoordinateBound F →
      ∃ A : X →L[ℝ] b.V, (∀ x, b.adjoint (A x).val = F x) ∧ ‖A‖ ≤ B)
    (F : X →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F) :
    ∃ A : X →L[ℝ] (cast (congrArg ACBlock h) b).V,
      (∀ x, (cast (congrArg ACBlock h) b).adjoint (A x).val = F x) ∧ ‖A‖ ≤ B := by
  subst d
  exact hl F hF

theorem gaussianMean_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (x : Fin d → E) : 0 ≤ gaussianMean x := by
  rw [gaussianMean_eq_synthesis]
  exact integral_nonneg fun _ => norm_nonneg _

private theorem runB_nonneg : 0 ≤ r.B := by
  unfold ACRun.B
  exact div_nonneg (by linarith [r.M_ge]) r.κ_pos.le

/-- Primal Gaussian cotype two on every finite stage, with a common constant. -/
theorem gaussian_primal_bound_in_stage [CompleteSpace X] (c : Construction r X) {m d : ℕ} (hm : 0 < m)
    {x : Fin d → X} (hx : ∀ i, x i ∈ c.E m) :
    Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ r.B * gaussianMean x := by
  by_cases hdim : d = 0
  · subst d
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero] using
      mul_nonneg (runB_nonneg (r := r)) (gaussianMean_nonneg x)
  have hd : 0 < d := Nat.pos_of_ne_zero hdim
  obtain ⟨k, L, hL, _⟩ := (c.lists d hd).2.2 d 0 hd le_rfl
    ⟨by simp, fun _ => by simp⟩ 1 zero_lt_one
  let n s := repeatStage d k m s
  let u s := c.idx (n s) d k
  have hs (s : ℕ) : Scheduled (n s) d k := repeatStage_scheduled hd s
  have hdim' s : r.dim (u s) = d := by
    have h := c.agreement (n s) d k (hs s)
    simpa only [hL] using h
  let b s := cast (congrArg ACBlock (hdim' s)) (r.block (u s))
  obtain ⟨F, hF, hFtest⟩ := exists_coordinate_test x
  have hpoint (s : ℕ) :
      Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ r.B *
        (b s).rowAverage (fun g => ‖gaussianSynthesis x g‖) := by
    let P := c.P (n s) d k
    let W := F.comp P.subtypeL
    have hsub : ‖P.subtypeL‖ ≤ 1 := P.subtypeL.opNorm_le_bound zero_le_one fun _ => by simp
    have hW : CoordinateBound W := coordinateBound_comp_contraction hF hsub
    have hfirst : c.firstFrom (u s) (n s) d k := ⟨hs s, le_rfl, fun _ _ _ _ hh => hh⟩
    obtain ⟨A, hA, hAnorm⟩ := reindex_lift (hdim' s) (r.block (u s))
      (fun F' hF' => by
        obtain ⟨A,ha,hn,_⟩ := lemma41 r X c (u s) (n s) d k hfirst F' hF'
        exact ⟨A,ha,hn⟩) W hW
    have hmem : c.E m ≤ P := stage_le_entry_domain c hm
      (show m ≤ n s by dsimp [n, repeatStage]; omega) (hs s)
    let y (i : Fin d) : P := ⟨x i,hmem (hx i)⟩
    have heval : (∑ i, (b s).adjoint (A (y i)).val i) = Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
      calc
        _ = ∑ i, F (x i) i := Finset.sum_congr rfl fun i _ =>
          congrArg (fun z : Hilb ℝ d => z i) (hA (y i))
        _ = _ := hFtest
    have hy (q : Hilb ℝ d) : ‖gaussianSynthesis y q‖ = ‖gaussianSynthesis x q‖ := by
      rw [← Submodule.norm_coe]
      simp only [gaussianSynthesis_apply, Submodule.coe_sum, Submodule.coe_smul]
      rfl
    have hh := primal_cotype_block_bound (b s) A y
    rw [heval] at hh
    simp_rw [hy] at hh
    refine hh.trans (mul_le_mul_of_nonneg_right hAnorm ?_)
    unfold ACBlock.rowAverage
    exact div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)
  exact ge_of_tendsto
    ((gaussian_frame_limit r u (repeatIndices_increasing c hd) hdim' x).const_mul r.B)
    (Eventually.of_forall hpoint)

private theorem reindex_quotient_extra {n d d' : ℕ} {e : Entry X n}
    {D : Hilb ℝ d →L[ℝ] X} (he : e = ⟨d,D,none⟩) (b : ACBlock d')
    (h : d' = e.d) {η : ℝ} {P Q : Submodule ℝ X}
    (J : Hilb ℝ (2 * n) →L[ℝ] X)
    (hq : QuotientStep η (cast (congrArg ACBlock h) b) (e.operator J) P Q) :
    QuotientStep η (cast (congrArg ACBlock (h.trans (congrArg Entry.d he))) b) D P Q := by
  subst e
  exact hq

/-- The dual Gaussian frame bound for an additional contraction on any stage list. -/
theorem gaussian_dual_bound_listed (c : Construction r X) {i k d : ℕ} (hi : 0 < i)
    {D : Hilb ℝ d →L[ℝ] X} (hD : c.entries i k = ⟨d,D,none⟩)
    (f : Fin d → Dual ℝ X) :
    c.η * (∑ a, f a (D (unitVec ℝ a))) ≤ gaussianMean f := by
  let n s := repeatStage i k 0 s
  let u s := c.idx (n s) i k
  have hs s : Scheduled (n s) i k := repeatStage_scheduled hi s
  let hd s := (c.agreement (n s) i k (hs s)).trans (congrArg Entry.d hD)
  let b s := cast (congrArg ACBlock (hd s)) (r.block (u s))
  have hbound (s : ℕ) :
      c.η * (∑ a, f a (D (unitVec ℝ a))) ≤
        (b s).rowAverage (fun g => ‖gaussianSynthesis f g‖) := by
    have hq : QuotientStep c.η (b s) D (c.P (n s) i k) (NextSpace c.E c.P (n s) i k) :=
      reindex_quotient_extra hD (r.block (u s)) (c.agreement (n s) i k (hs s))
        (c.J i) (c.quotient (n s) i k (hs s))
    have hb : (b s).admissible r.κ := admissible_cast_dim (hd s) _ (r.valid.1 _)
    obtain ⟨C,hC,_,hI⟩ := quotient_coordinate_bounds (b s) hb D _ _ hq
    exact dual_cotype_block_bound (b s) c.η D C hC hI f
  exact ge_of_tendsto (gaussian_frame_limit r u (repeatIndices_increasing c hi) hd f)
    (Eventually.of_forall hbound)

end ScalarPlusNuclear.Proofs
