import ScalarPlusNuclear.Proofs.QuotientLifting
import ScalarPlusNuclear.Proofs.Schedule

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ACRun}

private def inclusionCLM {P Q : Submodule ℝ X} (h : P ≤ Q) : P →L[ℝ] Q :=
  P.subtypeL.codRestrict Q fun x => h x.prop

private theorem inclusionCLM_norm_le {P Q : Submodule ℝ X} (h : P ≤ Q) :
    ‖inclusionCLM h‖ ≤ 1 := by
  refine (inclusionCLM h).opNorm_le_bound zero_le_one fun x => ?_
  change ‖x‖ ≤ 1 * ‖x‖
  rw [one_mul]

private theorem cast_block_admissible {d e : ℕ} (h : d = e) (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) : (cast (congrArg ACBlock h) b).admissible κ := by
  subst e
  exact hb

private theorem cast_block_extend {d e f : ℕ} (h : d = e)
    (b : ACBlock d) (a : ACBlock f) {M : ℝ} (hExt : ACBlock.extension a.S b.R M) :
    ACBlock.extension a.S (cast (congrArg ACBlock h) b).R M := by
  subst e
  exact hExt

private theorem split_stage_maps (c : Construction r X) {m : ℕ} (hm : 0 < m)
    {P Q : Submodule ℝ X} (hP : P = c.E m) (hQ : Q = c.P m 1 0) :
    ∃ (I : P →L[ℝ] Q) (J : Hilb ℝ (2 * m) →L[ℝ] Q),
      (∀ x : P, (I x).val = x.val) ∧ (∀ h, (J h).val = c.J m h) ∧
      (∀ (x : P) h, ‖I x + J h‖ = ‖x‖ + ‖h‖) ∧
      ∀ q : Q, ∃ x h, I x + J h = q := by
  have hs : Q = P ⊔ LinearMap.range (c.J m).toLinearMap := by rw [hP, hQ, c.first m hm]
  have hPQ : P ≤ Q := le_sup_left.trans hs.ge
  let I := inclusionCLM hPQ
  let J := (c.J m).codRestrict Q fun h =>
    (show LinearMap.range (c.J m).toLinearMap ≤ Q from le_sup_right.trans hs.ge)
      (LinearMap.mem_range_self _ _)
  refine ⟨I,J,fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro x h
    exact c.hilbertSum m hm x.val (hP.le x.prop) h
  · intro q
    have hq : q.val ∈ P ⊔ LinearMap.range (c.J m).toLinearMap := hs.le q.prop
    obtain ⟨x,hx,_,⟨h,rfl⟩,heq⟩ := Submodule.mem_sup.mp hq
    exact ⟨⟨x,hx⟩, h, Subtype.ext heq⟩

private theorem reindex_graph {n d d' : ℕ} (hd : d = d') {E : Submodule ℝ X}
    (L : Hilb ℝ d' →L[ℝ] X) (U : Hilb ℝ d' →L[ℝ] Hilb ℝ (2 * n))
    (J : Hilb ℝ (2 * n) →L[ℝ] X) (hG : GraphPair E L U) :
    ∃ (L' : Hilb ℝ d →L[ℝ] X) (U' : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
      GraphPair E L' U' ∧ Set.range (L + J.comp U) = Set.range (L' + J.comp U') := by
  subst d
  exact ⟨L,U,hG,rfl⟩

private theorem lift_before (c : Construction r X) {j n i k d : ℕ}
    (hfirst : c.firstFrom j n i k)
    (b : ACBlock d) (hb : b.admissible r.κ)
    (hex : ∀ l, l < j → ACBlock.extension b.S (r.block l).R r.M)
    (F : c.P n i k →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F)
    (G : Set X) (active : Prop)
    (hGraph : active → ∃ (L : Hilb ℝ d →L[ℝ] X) (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * i)),
      GraphPair (c.E i) L U ∧ G = Set.range (L + (c.J i).comp U))
    (hFzero : active → ∀ x : c.P n i k, x.val ∈ G → F x = 0) :
    ∃ A : c.P n i k →L[ℝ] b.V, (∀ x, b.adjoint (A x).val = F x) ∧
      ‖A‖ ≤ r.B ∧ (active → ∀ x : c.P n i k, x.val ∈ G → A x = 0) := by
  classical
  let T := quotientTime n i k
  let t₀ := hilbertTime i
  let B₀ := 2 * r.M / r.κ
  let bound (t : ℕ) := if active ∧ t₀ < t then B₀ + r.κ⁻¹ else B₀
  have hm : 0 ≤ r.M := zero_le_one.trans r.M_ge
  have hB₀ : 0 ≤ B₀ := div_nonneg (mul_nonneg (by norm_num) hm) r.κ_pos.le
  have hinv : 0 ≤ r.κ⁻¹ := inv_nonneg.mpr r.κ_pos.le
  have hBmin (t : ℕ) : B₀ ≤ bound t := by
    unfold bound
    split <;> linarith
  have hinvB (t : ℕ) : r.κ⁻¹ ≤ bound t := by
    refine le_trans ?_ (hBmin t)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [r.M_ge]) r.κ_pos.le
  have hBmax (t : ℕ) : bound t ≤ r.B := by
    have hmax : B₀ + r.κ⁻¹ ≤ r.B := by
      unfold B₀ ACRun.B
      rw [inv_eq_one_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) r.κ_pos.le
    unfold bound
    split
    · exact hmax
    · linarith
  have hT : constructionChain c T = c.P n i k := constructionChain_before_quotient c hfirst.1
  have htarget {t : ℕ} (ht : t ≤ T) : constructionChain c t ≤ c.P n i k :=
    (constructionChain_monotone c ht).trans hT.le
  let Ft (t : ℕ) (ht : t ≤ T) := F.comp (inclusionCLM (htarget ht))
  have hFt (t : ℕ) (ht : t ≤ T) : CoordinateBound (Ft t ht) :=
    coordinateBound_comp_contraction hF (inclusionCLM_norm_le _)
  have hGmem (ha : active) {t : ℕ} (ht : t₀ < t) {x : X} (hx : x ∈ G) :
      x ∈ constructionChain c t := by
    obtain ⟨L,U,hLU,rfl⟩ := hGraph ha
    rcases hx with ⟨u,rfl⟩
    apply constructionChain_monotone c (Nat.succ_le_of_lt ht)
    rw [constructionChain_after_hilbert c hfirst.1.1, c.first i hfirst.1.1, Submodule.mem_sup]
    exact ⟨L u, hLU.2.2.1.2 u, c.J i (U u), ⟨U u,rfl⟩, rfl⟩
  have hbase : constructionChain c 0 = ⊥ := by
    have hh : hilbertTime 1 = 0 := rfl
    exact (hh ▸ constructionChain_before_hilbert c (n := 1) (by decide)).trans c.initial
  have hrun (t : ℕ) (ht : t ≤ T) :
      ∃ A : constructionChain c t →L[ℝ] b.V,
        ‖A‖ ≤ bound t ∧ (∀ x, b.adjoint (A x).val = Ft t ht x) ∧
        (active → t₀ < t → ∀ x : constructionChain c t, x.val ∈ G → A x = 0) := by
    induction t with
    | zero =>
      refine ⟨(0 : constructionChain c 0 →L[ℝ] b.V), ?_, ?_, fun _ ht' => (Nat.not_lt_zero _ ht').elim⟩
      · exact ContinuousLinearMap.opNorm_zero.trans_le (hB₀.trans (hBmin 0))
      · intro x
        have hx : x = 0 := Subtype.ext (by simpa [hbase] using x.prop)
        rw [hx, map_zero, map_zero]
        exact (blockAdjointLinear b).map_zero
    | succ t ih =>
      have ht' := Nat.le_of_succ_le ht
      obtain ⟨A,hA,hAadj,hAg⟩ := ih ht'
      have hPQ : constructionChain c t ≤ constructionChain c (t + 1) :=
        constructionChain_monotone c (Nat.le_succ t)
      have hrest (x : constructionChain c t) (hx : x.val ∈ constructionChain c (t + 1)) :
          b.adjoint (A x).val = Ft (t + 1) ht ⟨x.val,hx⟩ := hAadj x
      by_cases hs : active ∧ t = t₀
      · obtain ⟨hactive,rfl⟩ := hs
        obtain ⟨L,U,hLU,hGR⟩ := hGraph hactive
        have hi := hfirst.1.1
        have hP := constructionChain_before_hilbert c hi
        have hQ := constructionChain_after_hilbert c hi
        obtain ⟨I,J,hI,hJ,hN,hS⟩ := split_stage_maps c hi hP hQ
        let L₀ := L.codRestrict (constructionChain c t₀) (fun x => hP.ge (hLU.2.2.1.2 x))
        have hL₀ : ‖L₀‖ ≤ 1 := L₀.opNorm_le_bound zero_le_one
          fun x => L.le_of_opNorm_le hLU.2.2.1.1 x
        have hKA x : Ft (t₀ + 1) ht (I (L₀ x) + J (U x)) = 0 := by
          apply hFzero hactive
          change (I (L₀ x) + J (U x)).val ∈ G
          rw [Submodule.coe_add, hI,hJ,hGR]
          exact ⟨x,rfl⟩
        have hAa (x : constructionChain c t₀) :
            b.adjoint (A x).val = Ft (t₀ + 1) ht (I x) := by
          have he : I x = ⟨x.val,hPQ x.prop⟩ := Subtype.ext (hI x)
          rw [he]
          exact hrest x _
        have hAB : ‖A‖ ≤ B₀ := by simpa only [bound, lt_irrefl, and_false, ite_false] using hA
        obtain ⟨W,hW,hWadj,_,hWzero⟩ :=
          extend_graph_hilbert_sum_lift hb r.κ_pos I J hN hS (Ft (t₀ + 1) ht)
            (hFt _ ht) A hAa L₀ hL₀ U hLU.2.2.2 hKA hAB
        refine ⟨W, ?_, hWadj, fun _ _ x hx => ?_⟩
        · simpa only [bound, hactive, true_and, Nat.lt_succ_self, ite_true] using hW
        · rw [hGR] at hx
          obtain ⟨u,hu⟩ := hx
          have he : I (L₀ u) + J (U u) = x := by
            apply Subtype.ext
            rw [Submodule.coe_add, hI,hJ]
            exact hu
          rw [← he]
          exact hWzero u
      · have hkeep : active → t₀ < t + 1 → t₀ < t := by
          intro ha ht₀
          by_contra! hn'
          have ht₀' : t = t₀ := by omega
          exact hs ⟨ha,ht₀'⟩
        have hsB : bound (t + 1) = bound t := by
          unfold bound
          have he : (active ∧ t₀ < t + 1) ↔ (active ∧ t₀ < t) :=
            ⟨fun h => ⟨h.1,hkeep h.1 h.2⟩, fun h => ⟨h.1,h.2.trans (Nat.lt_succ_self _)⟩⟩
          simp only [he]
        have done (W : constructionChain c (t + 1) →L[ℝ] b.V)
            (hw : ‖W‖ ≤ bound t)
            (hwadj : ∀ q, b.adjoint (W q).val = Ft (t + 1) ht q)
            (hwres : ∀ (x : constructionChain c t)
              (hx : x.val ∈ constructionChain c (t + 1)), W ⟨x.val,hx⟩ = A x) :
            ∃ A' : constructionChain c (t + 1) →L[ℝ] b.V, ‖A'‖ ≤ bound (t + 1) ∧
              (∀ x, b.adjoint (A' x).val = Ft (t + 1) ht x) ∧
              (active → t₀ < t + 1 → ∀ x : constructionChain c (t + 1),
                x.val ∈ G → A' x = 0) := by
          refine ⟨W, by rwa [hsB], hwadj, fun ha hlt x hx => ?_⟩
          let x₀ : constructionChain c t := ⟨x.val,hGmem ha (hkeep ha hlt) hx⟩
          have he : x = ⟨x₀.val,x.prop⟩ := Subtype.ext rfl
          rw [he, hwres x₀ x.prop]
          exact hAg ha (hkeep ha hlt) x₀ hx
        rcases constructionChain_location t with ⟨m,hm,htm⟩ | ⟨m,p,q,hsched,htm⟩
        · have hP : constructionChain c t = c.E m := htm ▸ constructionChain_before_hilbert c hm
          have hQ : constructionChain c (t + 1) = c.P m 1 0 :=
            htm ▸ constructionChain_after_hilbert c hm
          obtain ⟨I,J,hI,_,hN,hS⟩ := split_stage_maps c hm hP hQ
          have hAa (x : constructionChain c t) :
              b.adjoint (A x).val = Ft (t + 1) ht (I x) := by
            have he : I x = ⟨x.val,hPQ x.prop⟩ := Subtype.ext (hI x)
            rw [he]
            exact hrest x _
          obtain ⟨W,hW,hWadj,hWres⟩ :=
            extend_hilbert_sum_lift hb r.κ_pos I J hN hS (Ft (t + 1) ht)
              (hFt _ ht) A hAa hA (hinvB t)
          exact done W hW hWadj fun x hx =>
            (congrArg W (Subtype.ext (hI x).symm : ⟨x.val,hx⟩ = I x)).trans (hWres x)
        · have hlt : c.idx m p q < j := quotientIndex_lt_before_firstFrom c hfirst hsched
            (by rw [← htm]; exact Nat.lt_of_succ_le ht)
          let b' := cast (congrArg ACBlock (c.agreement m p q hsched)) (r.block (c.idx m p q))
          let D' := (c.entries p q).operator (c.J p)
          have hb' : b'.admissible r.κ := cast_block_admissible (c.agreement m p q hsched) _ (r.valid.1 _)
          have hExt' : ACBlock.extension b.S b'.R r.M := cast_block_extend (c.agreement m p q hsched) _ _ (hex _ hlt)
          have hquot : QuotientStep c.η b' D' (constructionChain c t)
              (constructionChain c (t + 1)) := by
            rw [htm, constructionChain_before_quotient c hsched,
              constructionChain_after_quotient c hsched]
            exact c.quotient m p q hsched
          obtain ⟨W,hW,hWadj,hWres⟩ := extend_earlier_quotient_lift b' b hb' hb r.κ_pos
            hm c.η_pos.le c.small (hBmin t) hExt' hquot (Ft (t + 1) ht)
            (hFt _ ht) A hA hrest
          exact done W hW hWadj hWres
  obtain ⟨A,hA,hAadj,hAg⟩ := hrun T le_rfl
  let res := A.comp (inclusionCLM hT.ge)
  refine ⟨res, ?_, ?_, fun ha x hx => ?_⟩
  · intro x
    have h := hAadj (inclusionCLM hT.ge x)
    have he : inclusionCLM (htarget (show T ≤ T from le_rfl)) (inclusionCLM hT.ge x) = x :=
      Subtype.ext rfl
    change b.adjoint (res x).val = _
    exact h.trans (congrArg F he)
  · exact ((A.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (inclusionCLM_norm_le _))).trans (hA.trans (hBmax T))
  · exact hAg ha (hilbertTime_lt_quotientTime_origin hfirst.1) (inclusionCLM hT.ge x) hx

theorem lemma41 : ScalarPlusNuclear.Lemma41 := by
  intro r X _ _ _ c j n i k hfirst F hF
  let e := c.entries i k
  let D := e.operator (c.J i)
  let G := Set.range D
  let active := c.idx n i k = j ∧ e.U.isSome = true ∧ KillsRange D F
  have hGraph : active → ∃ (L : Hilb ℝ (r.dim j) →L[ℝ] X)
      (U : Hilb ℝ (r.dim j) →L[ℝ] Hilb ℝ (2 * i)),
      GraphPair (c.E i) L U ∧ G = Set.range (L + (c.J i).comp U) := by
    intro ha
    have hd : r.dim j = e.d := by rw [← ha.1]; exact c.agreement n i k hfirst.1
    have ha' := ha.2.1
    have hallowed := (c.lists i hfirst.1.1).1 k
    change e.allowed (c.E i) at hallowed
    cases hU : e.U with
    | none => simp [hU] at ha'
    | some U =>
      have hGp : GraphPair (c.E i) e.L U := by simpa only [Entry.allowed, hU] using hallowed
      have hG : G = Set.range (e.L + (c.J i).comp U) := by simp only [G,D,Entry.operator,hU]
      rw [hG]
      exact reindex_graph hd e.L U (c.J i) hGp
  obtain ⟨A,hA,hAfilled,hAg⟩ := lift_before c hfirst (r.block j) (r.valid.1 j)
    (fun l hl => (r.valid.2.1 l j hl).1) F hF G active hGraph (fun ha => ha.2.2)
  exact ⟨A,hA,hAfilled, fun hij hsome hzero => hAg ⟨hij,hsome,hzero⟩⟩

end ScalarPlusNuclear.Proofs
