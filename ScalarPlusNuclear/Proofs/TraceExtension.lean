import ScalarPlusNuclear.Proofs.ChainOperators
import ScalarPlusNuclear.Proofs.ExtendBlockOperators
import ScalarPlusNuclear.Proofs.Schedule

noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ACRun}

private theorem extend_at_later_quotient (c : Construction r X)
    {j n i k : ℕ} (hs : Scheduled n i k) (hj : j < c.idx n i k)
    (hPQ : c.P n i k ≤ NextSpace c.E c.P n i k)
    (A : c.P n i k →L[ℝ] (r.block j).V) (hA : ‖A‖ ≤ r.B) :
    ∃ F : NextSpace c.E c.P n i k →L[ℝ] (r.block j).V, ‖F‖ ≤ r.B ∧
      ∀ x, F (Submodule.inclusion hPQ x) = A x := by
  let l := c.idx n i k
  have h := c.agreement n i k hs
  let b := cast (congrArg ACBlock h) (r.block l)
  have hb : b.admissible r.κ ∧ ACBlock.extension b.V (r.block j).V r.M := by
    have hbk := r.valid.1 l
    have hext := (r.valid.2.1 j l hj).2
    have lift {d e : ℕ} (h : d = e) (b₀ : ACBlock d) :
        b₀.admissible r.κ → ACBlock.extension b₀.V (r.block j).V r.M →
          (cast (congrArg ACBlock h) b₀).admissible r.κ ∧
            ACBlock.extension (cast (congrArg ACBlock h) b₀).V (r.block j).V r.M := by
      subst e
      exact And.intro
    exact lift h _ hbk hext
  have hM : 0 ≤ r.M := zero_le_one.trans r.M_ge
  have hsmall : r.M * (2 * c.η / r.κ) ≤ 1 := by
    have ha : 0 ≤ 2 * c.η / r.κ :=
      div_nonneg (mul_nonneg (by norm_num) c.η_pos.le) r.κ_pos.le
    have hs := c.small
    nlinarith
  exact extend_operator_over_later_block b (r.block j) hb.1 r.κ_pos c.η_pos.le
    hM hsmall hb.2 _ _ _ hPQ (c.quotient n i k hs) A hA

theorem extend_lift_from_firstFrom (c : Construction r X) {j n i k : ℕ}
    (hs : c.firstFrom j n i k) (A : c.P n i k →L[ℝ] (r.block j).V)
    (hA : ‖A‖ ≤ r.B)
    (hzero : j = c.idx n i k → KillsRange ((c.entries i k).operator (c.J i)) A) :
    ∃ F : X →L[ℝ] (r.block j).V, ‖F‖ ≤ r.B ∧ ∀ x : c.P n i k, F x.val = A x := by
  let t₀ := quotientTime n i k
  have hpre := constructionChain_before_quotient c hs.1
  have hpost := constructionChain_after_quotient c hs.1
  have hPQ : c.P n i k ≤ NextSpace c.E c.P n i k := by
    rw [← hpre, ← hpost]
    exact constructionChain_monotone c (Nat.le_succ _)
  have hmid : ∃ F : NextSpace c.E c.P n i k →L[ℝ] (r.block j).V, ‖F‖ ≤ r.B ∧
      ∀ x, F (Submodule.inclusion hPQ x) = A x := by
    rcases hs.2.1.eq_or_lt with he | hlt
    · exact extend_operator_over_annihilated_block _ _ _ _ hPQ (c.quotient n i k hs.1)
        A hA (hzero he)
    · exact extend_at_later_quotient c hs.1 hlt hPQ A hA
  obtain ⟨A₁, hA₁, hres₁⟩ := hmid
  let U := fun m => constructionChain c (t₀ + 1 + m)
  have hU : Monotone U := fun _ _ h => constructionChain_monotone c (Nat.add_le_add_left h _)
  have hd : Dense (↑(⨆ m, U m) : Set X) := by
    apply (constructionChain_dense c).mono
    intro x hx
    obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ (constructionChain_monotone c).directed_le).mp hx
    exact Submodule.mem_iSup_of_mem m (constructionChain_monotone c (Nat.le_add_left _ _) hm)
  have hq : U 0 = NextSpace c.E c.P n i k := hpost
  let inc : U 0 →ₗᵢ[ℝ] NextSpace c.E c.P n i k :=
    { toLinearMap := Submodule.inclusion hq.le
      norm_map' := fun _ => rfl }
  let A₀ := A₁.comp inc.toContinuousLinearMap
  have hA₀ : ‖A₀‖ ≤ r.B := by
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg A₁) inc.norm_toContinuousLinearMap_le).trans hA₁)
  have hstep (t : ℕ) (ht : t₀ < t) :
      ∀ (hle : constructionChain c t ≤ constructionChain c (t + 1))
        (F : constructionChain c t →L[ℝ] (r.block j).V), ‖F‖ ≤ r.B →
        ∃ F' : constructionChain c (t + 1) →L[ℝ] (r.block j).V, ‖F'‖ ≤ r.B ∧
          ∀ x, F' (Submodule.inclusion hle x) = F x := by
    rcases constructionChain_location t with ⟨m, hm, rfl⟩ | ⟨m, p, q, hsch, rfl⟩
    · rw [constructionChain_before_hilbert c hm, constructionChain_after_hilbert c hm]
      intro hle F hF
      exact extend_operator_over_hilbert_sum _ _ hle (c.J m) (c.first m hm)
        (c.hilbertSum m hm) F hF
    · have hj : j < c.idx m p q := hs.2.1.trans_lt (quotientIndex_lt_of_time_lt c hs.1 hsch ht)
      rw [constructionChain_before_quotient c hsch, constructionChain_after_quotient c hsch]
      exact fun hle F hF => extend_at_later_quotient c hsch hj hle F hF
  have hstepU (m : ℕ) (F : U m →L[ℝ] (r.block j).V) (hF : ‖F‖ ≤ r.B) :
      ∃ F' : U (m + 1) →L[ℝ] (r.block j).V, ‖F'‖ ≤ r.B ∧
        ∀ x, F' (Submodule.inclusion (hU (Nat.le_succ m)) x) = F x :=
    hstep (t₀ + 1 + m) (by omega) _ F hF
  let _ : CompleteSpace (r.block j).V := FiniteDimensional.complete ℝ _
  obtain ⟨F, hF, hres⟩ := extend_operator_along_chain U hU hd r.B A₀ hA₀ hstepU
  refine ⟨F, hF, ?_⟩
  intro x
  have hx : x.val ∈ U 0 := hq.ge (hPQ x.property)
  exact (hres ⟨x.val, hx⟩).trans (hres₁ x)

end ScalarPlusNuclear.Proofs

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem tendsto_apply_of_dense_eventual_agreement (S : Set X) (hd : Dense S)
    (A : ℕ → X →L[ℝ] Y) (F : X →L[ℝ] Y) {B : ℝ} (hB : ∀ n, ‖A n‖ ≤ B)
    (heq : ∀ x ∈ S, ∀ᶠ n in atTop, A n x = F x) (x : X) :
    Tendsto (fun n => A n x) atTop (𝓝 (F x)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hB₀ := (norm_nonneg (A 0)).trans (hB 0)
  let C := B + ‖F‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd x) (ε / C) (div_pos hε hC)
  have hclose : ‖x - y‖ * C < ε := (lt_div_iff₀ hC).1 (by rwa [dist_eq_norm] at hxy)
  filter_upwards [heq y hy] with n hn
  rw [dist_eq_norm]
  have ha : A n x - F x = A n (x - y) + F (y - x) := by
    rw [map_sub, map_sub, hn]
    abel
  calc
    ‖A n x - F x‖ = ‖A n (x - y) + F (y - x)‖ := congrArg norm ha
    _ ≤ ‖A n (x - y)‖ + ‖F (y - x)‖ := norm_add_le _ _
    _ ≤ B * ‖x - y‖ + ‖F‖ * ‖y - x‖ :=
      add_le_add ((A n).le_of_opNorm_le (hB n) _) (F.le_opNorm _)
    _ ≤ ‖x - y‖ * C := by rw [norm_sub_rev y x]; dsimp [C]; nlinarith [norm_nonneg (x - y)]
    _ < ε := hclose

end ScalarPlusNuclear.Proofs
