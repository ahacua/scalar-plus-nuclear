import ScalarPlusNuclear.Proofs.Blocks
import ScalarPlusNuclear.Proofs.Schedule
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.Sequences

noncomputable section

open Filter Metric
open scoped Topology

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def UnitBoundOn (P : Submodule ℝ X) (f : Dual ℝ X) : Prop :=
  ∀ x ∈ P, ‖f x‖ ≤ ‖x‖

private theorem unitBoundOn_of_opNorm (P : Submodule ℝ X) (f : Dual ℝ X)
    (hf : ‖f‖ ≤ 1) : UnitBoundOn P f :=
  fun x _ => f.le_of_opNorm_le hf x |>.trans_eq (one_mul _)

private def ExtensionStep (θ : ℝ) (P Q : Submodule ℝ X) : Prop :=
  ∀ f : Dual ℝ X, ‖f‖ ≤ 1 →
    ∃ F : Dual ℝ X, ‖F‖ ≤ 1 ∧ (∀ x ∈ P, F x = f x) ∧
      ∀ (g : Dual ℝ X) (a : ℝ), ‖g‖ ≤ 1 → |a| ≤ 1 - θ →
        UnitBoundOn P (f + a • g) → UnitBoundOn Q (F + a • g)

private theorem extensionAlong {θ : ℝ} {U : ℕ → Submodule ℝ X}
    (hU : Monotone U) (step : ∀ n, ExtensionStep θ (U n) (U (n + 1)))
    {i j : ℕ} (hij : i ≤ j) : ExtensionStep θ (U i) (U j) := by
  induction j, hij using Nat.le_induction with
  | base => exact fun f hf => ⟨f, hf, fun _ _ => rfl, fun _ _ _ _ h => h⟩
  | succ j hij ih =>
    intro f hf
    obtain ⟨F, hF, hFi, hFperturb⟩ := ih f hf
    obtain ⟨G, hG, hGj, hGperturb⟩ := step j F hF
    exact ⟨G, hG, fun x hx => (hGj x (hU hij hx)).trans (hFi x hx),
      fun g a hg ha h => hGperturb g a hg ha (hFperturb g a hg ha h)⟩

private theorem eventually_separated (P : Submodule ℝ X) [FiniteDimensional ℝ P]
    (x : ℕ → X) (hx : ∀ k, ‖x k‖ = 1)
    (hw : ∀ f : Dual ℝ X, Tendsto (fun k => f (x k)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, (1 : ℝ) / 3 ≤ infDist (x k) (P : Set X) := by
  by_contra h
  have hfrequent : ∃ᶠ k in atTop, infDist (x k) (P : Set X) < 1 / 3 := by
    simpa only [not_le] using not_eventually.mp h
  have hwitness (n : ℕ) : ∃ k : ℕ, n ≤ k ∧ ∃ z : P, ‖x k - z.val‖ < 1 / 3 := by
    obtain ⟨k, hk, hdist⟩ := ((eventually_ge_atTop n).and_frequently hfrequent).exists
    obtain ⟨z, hz, hzdist⟩ := (infDist_lt_iff (show (P : Set X).Nonempty from ⟨0, P.zero_mem⟩)).mp hdist
    exact ⟨k, hk, ⟨z, hz⟩, by simpa only [dist_eq_norm] using hzdist⟩
  choose k hk z hz using hwitness
  have hzbound (n : ℕ) : z n ∈ closedBall (0 : P) 2 := by
    have ht := norm_sub_rev (x (k n)) (z n).val
    have hsum := norm_sub_le ((z n).val - x (k n)) (-x (k n))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hx, ← ht] at hsum
    simpa only [mem_closedBall, dist_zero_right, Submodule.norm_coe] using
      (show ‖(z n).val‖ ≤ 2 by linarith [hz n])
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  obtain ⟨y, _, u, hu, hy⟩ :=
    tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : P)) (r := 2)) hzbound
  have hyval : Tendsto (fun n => (z (u n)).val) atTop (𝓝 y.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hy
  have hyNorm : 2 / 3 ≤ ‖y.val‖ := by
    refine ge_of_tendsto hyval.norm (Eventually.of_forall fun n => ?_)
    have ht := norm_sub_le (x (k (u n)) - (z (u n)).val) (-(z (u n)).val)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hx] at ht
    linarith [hz (u n)]
  obtain ⟨g, hg, hgy⟩ := exists_dual_vector'' ℝ y.val
  have hkTop : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hzero : Tendsto (fun n => g (x (k (u n)))) atTop (𝓝 0) :=
    (hw g).comp (hkTop.comp hu.tendsto_atTop)
  have hzlim : Tendsto (fun n => g ((z (u n)).val)) atTop (𝓝 (g y.val)) :=
    g.continuous.continuousAt.tendsto.comp hyval
  have habs : ‖(0 : ℝ) - g y.val‖ ≤ 1 / 3 := by
    refine le_of_tendsto (hzero.sub hzlim).norm (Eventually.of_forall fun n => ?_)
    rw [← map_sub]
    exact (g.le_of_opNorm_le hg _).trans (by linarith [hz (u n)])
  simp only [zero_sub, norm_neg, hgy] at habs
  change ‖(‖y.val‖ : ℝ)‖ ≤ 1 / 3 at habs
  rw [norm_norm] at habs
  linarith

private theorem exists_norming_quotient (P : Submodule ℝ X) [FiniteDimensional ℝ P] (x : X) :
    ∃ g : Dual ℝ X, ‖g‖ ≤ 1 ∧ (∀ y ∈ P, g y = 0) ∧ g x = infDist x (P : Set X) := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have : IsClosed (P : Set X) := P.closed_of_finiteDimensional
  obtain ⟨g, hg, hv⟩ := exists_dual_vector'' ℝ ((P.mkQL : X →L[ℝ] X ⧸ P) x)
  refine ⟨g.comp P.mkQL, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    have H : ‖P.mkQL y‖ ≤ ‖y‖ := Submodule.Quotient.norm_mk_le P y
    rw [ContinuousLinearMap.comp_apply, one_mul]
    exact ((g.le_of_opNorm_le hg (P.mkQL y)).trans_eq (one_mul _)).trans H
  · intro y hy
    change g (Submodule.Quotient.mk y : X ⧸ P) = 0
    rw [(Submodule.Quotient.mk_eq_zero P).mpr hy, map_zero]
  · change g (Submodule.Quotient.mk x : X ⧸ P) = ‖(Submodule.Quotient.mk x : X ⧸ P)‖ at hv
    change g (Submodule.Quotient.mk x : X ⧸ P) = _
    rw [hv]
    exact QuotientAddGroup.norm_mk x

private theorem extend_bounded {P : Submodule ℝ X} (f : Dual ℝ X) (hf : UnitBoundOn P f) :
    ∃ g : Dual ℝ X, ‖g‖ ≤ 1 ∧ ∀ x ∈ P, g x = f x := by
  let F := f.comp P.subtypeL
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq P F
  refine ⟨g, hn.trans_le (F.opNorm_le_bound zero_le_one fun x => ?_), fun x hx => hg ⟨x,hx⟩⟩
  simpa only [F, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, one_mul,
    Submodule.norm_coe] using hf x.val x.prop

private theorem next_witness {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (U : ℕ → Submodule ℝ X) (hU : Monotone U)
    (hdense : Dense (↑(⨆ p, U p) : Set X))
    (hfinite : ∀ p, FiniteDimensional ℝ (U p))
    (hstep : ∀ n, ExtensionStep θ (U n) (U (n + 1)))
    (x : ℕ → X) (hx : ∀ k, ‖x k‖ = 1)
    (hw : ∀ f : Dual ℝ X, Tendsto (fun k => f (x k)) atTop (𝓝 0))
    (i k : ℕ) (f : Dual ℝ X) (hf : ‖f‖ ≤ 1) :
    ∃ (j l : ℕ) (y : X) (F : Dual ℝ X),
      i < j ∧ k < l ∧ y ∈ U j ∧ ‖x l - y‖ < (1 - θ) / 16 ∧
      ‖F‖ ≤ 1 ∧ (∀ z ∈ U i, F z = f z) ∧ (1 - θ) / 4 ≤ ‖F y‖ := by
  have := hfinite i
  obtain ⟨l, hkl, hdist⟩ :=
    ((eventually_gt_atTop k).and (eventually_separated (U i) x hx hw)).exists
  obtain ⟨y, hy, hxy⟩ := hdense.exists_dist_lt (x l) (show 0 < (1 - θ) / 16 by linarith)
  obtain ⟨j₀, hj₀⟩ := (Submodule.mem_iSup_of_directed U hU.directed_le).mp hy
  let j := max j₀ (i + 1)
  have hij : i < j := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)
  have hyj : y ∈ U j := hU (le_max_left _ _) hj₀
  rw [dist_eq_norm] at hxy
  have hysep : 1 / 4 ≤ infDist y (U i : Set X) := by
    have hlip := (infDist_le_infDist_add_dist (x := x l) (y := y) (s := (U i : Set X)))
    rw [dist_eq_norm] at hlip
    linarith
  obtain ⟨g, hg, hgzero, hgy⟩ := exists_norming_quotient (U i) y
  obtain ⟨F₀, hF₀, hF₀val, hperturb⟩ := extensionAlong hU hstep hij.le f hf
  let a := 1 - θ
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have perturb (s : ℝ) (hs : |s| ≤ a) : UnitBoundOn (U j) (F₀ + s • g) := by
    refine hperturb g s hg hs fun z hz => ?_
    simpa [hgzero z hz] using unitBoundOn_of_opNorm (U i) f hf z hz
  have hGpos := perturb a (abs_of_nonneg ha).le
  have hGneg := perturb (-a) (by rw [abs_neg, abs_of_nonneg ha])
  have hlarge : a / 4 ≤ ‖(F₀ + a • g) y‖ ∨ a / 4 ≤ ‖(F₀ + (-a) • g) y‖ := by
    suffices hs : a / 4 ≤ a * g y by
      rw [add_apply, add_apply,
        smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hy' : 0 ≤ F₀ y
      · left
        exact le_trans (by linarith) (le_abs_self _)
      · right
        exact le_trans (by nlinarith) (neg_le_abs _)
    rw [hgy, div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hysep ha]
  rcases hlarge with hpos | hneg
  · obtain ⟨F, hF, hval⟩ := extend_bounded (F₀ + a • g) hGpos
    refine ⟨j, l, y, F, hij, hkl, hyj, hxy, hF, ?_, ?_⟩
    · intro z hz
      rw [hval z (hU hij.le hz)]
      simp [hgzero z hz, hF₀val z hz]
    · rwa [hval y hyj]
  · obtain ⟨F, hF, hval⟩ := extend_bounded (F₀ + (-a) • g) hGneg
    refine ⟨j, l, y, F, hij, hkl, hyj, hxy, hF, ?_, ?_⟩
    · intro z hz
      rw [hval z (hU hij.le hz)]
      simp [hgzero z hz, hF₀val z hz]
    · rwa [hval y hyj]

private theorem glue_functionals (U : ℕ → Submodule ℝ X) (hU : Monotone U)
    (f : ℕ → Dual ℝ X) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hagree : ∀ n x, x ∈ U n → f (n + 1) x = f n x) :
    ∃ F : Dual ℝ X, ‖F‖ ≤ 1 ∧ ∀ n x, x ∈ U n → F x = f n x := by
  classical
  have eq_of_le {n m : ℕ} (hnm : n ≤ m) (x : X) (hx : x ∈ U n) : f m x = f n x := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => exact (hagree m x (hU hnm hx)).trans ih
  let V := ⨆ n, U n
  have hex (x : V) : ∃ n, x.val ∈ U n :=
    (Submodule.mem_iSup_of_directed U hU.directed_le).mp x.prop
  let value (x : V) := f (hex x).choose x.val
  have value_eq (x : V) (n : ℕ) (hx : x.val ∈ U n) : value x = f n x :=
    (eq_of_le (le_max_left (hex x).choose n) x.val (hex x).choose_spec).symm.trans
      (eq_of_le (le_max_right (hex x).choose n) x.val hx)
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := value
      map_add' := by
        intro x y
        obtain ⟨i, hi⟩ := hex x
        obtain ⟨j, hj⟩ := hex y
        have hx := hU (le_max_left i j) hi
        have hy := hU (le_max_right i j) hj
        rw [value_eq (x + y) (max i j) ((U _).add_mem hx hy),
          value_eq x (max i j) hx, value_eq y (max i j) hy]
        exact map_add _ _ _
      map_smul' := by
        intro a x
        obtain ⟨i, hi⟩ := hex x
        rw [value_eq (a • x) i ((U i).smul_mem a hi), value_eq x i hi]
        exact map_smul _ _ _ }
  have hL : ∀ x, ‖L x‖ ≤ 1 * ‖x‖ := fun x => (f _).le_of_opNorm_le (hf _) x.val
  let G := L.mkContinuous 1 hL
  obtain ⟨F, hF, hnorm⟩ := exists_extension_norm_eq V G
  refine ⟨F, hnorm.trans_le (L.mkContinuous_norm_le zero_le_one hL), ?_⟩
  intro n x hx
  let xv : V := ⟨x, le_iSup U n hx⟩
  exact (hF xv).trans (value_eq xv n hx)

private structure SchurState (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  stage : ℕ
  index : ℕ
  f : Dual ℝ X
  bounded : ‖f‖ ≤ 1

private theorem no_normalized_weak_null {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (U : ℕ → Submodule ℝ X) (hU : Monotone U)
    (hdense : Dense (↑(⨆ p, U p) : Set X))
    (hfinite : ∀ p, FiniteDimensional ℝ (U p))
    (hstep : ∀ n, ExtensionStep θ (U n) (U (n + 1)))
    (x : ℕ → X) (hx : ∀ k, ‖x k‖ = 1)
    (hw : ∀ f : Dual ℝ X, Tendsto (fun k => f (x k)) atTop (𝓝 0)) : False := by
  have hn (s : SchurState X) : ∃ t : SchurState X,
      s.stage < t.stage ∧ s.index < t.index ∧ (∀ z ∈ U s.stage, t.f z = s.f z) ∧
      ∃ y ∈ U t.stage, ‖x t.index - y‖ < (1 - θ) / 16 ∧ (1 - θ) / 4 ≤ ‖t.f y‖ := by
    obtain ⟨j, l, y, F, hij, hkl, hyj, hxy, hF, hFval, hy⟩ :=
      next_witness hθ₀ hθ U hU hdense hfinite hstep x hx hw s.stage s.index s.f s.bounded
    exact ⟨⟨j, l, F, hF⟩, hij, hkl, hFval, y, hyj, hxy, hy⟩
  choose advance hadvance using hn
  let state : ℕ → SchurState X := Nat.rec ⟨0, 0, 0, by simp⟩ fun _ s => advance s
  have hs n := hadvance (state n)
  have hmono : Monotone fun n => (state n).stage :=
    (strictMono_nat_of_lt_succ fun n => (hs n).1).monotone
  have hiTop : Tendsto (fun n => (state n).index) atTop atTop :=
    (strictMono_nat_of_lt_succ fun n => (hs n).2.1).tendsto_atTop
  obtain ⟨F, hF, hFval⟩ := glue_functionals (fun n => U (state n).stage) (hU.comp hmono)
    (fun n => (state n).f) (fun n => (state n).bounded) fun n => (hs n).2.2.1
  have hlimit := (hw F).comp hiTop
  have hlarge (n : ℕ) : (1 - θ) / 8 ≤ ‖F (x (state (n + 1)).index)‖ := by
    obtain ⟨y, hy, hdist, hlower⟩ := (hs n).2.2.2
    change y ∈ U (state (n + 1)).stage at hy
    change ‖x (state (n + 1)).index - y‖ < (1 - θ) / 16 at hdist
    change (1 - θ) / 4 ≤ ‖(state (n + 1)).f y‖ at hlower
    rw [← hFval (n + 1) y hy] at hlower
    have H := F.le_of_opNorm_le hF (x (state (n + 1)).index - y)
    rw [one_mul, map_sub] at H
    have H' := norm_sub_le (F (x (state (n + 1)).index)) (F (x (state (n + 1)).index) - F y)
    rw [sub_sub_cancel] at H'
    linarith
  have hzero := hlimit.comp (show Tendsto (fun n : ℕ => n + 1) atTop atTop from
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  have hfinal := ge_of_tendsto hzero.norm (Eventually.of_forall hlarge)
  simp only [norm_zero] at hfinal
  linarith

private theorem schur_of_extensionSteps {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (U : ℕ → Submodule ℝ X) (hU : Monotone U)
    (hdense : Dense (↑(⨆ p, U p) : Set X))
    (hfinite : ∀ p, FiniteDimensional ℝ (U p))
    (hstep : ∀ n, ExtensionStep θ (U n) (U (n + 1))) :
    HasSchurProperty ℝ X := by
  intro x y hw
  let z := fun n => x n - y
  have hz (f : Dual ℝ X) : Tendsto (fun n => f (z n)) atTop (𝓝 0) := by
    simpa only [z, map_sub, sub_self] using (hw f).sub_const (f y)
  suffices hz0 : Tendsto z atTop (𝓝 0) by
    simpa only [z, sub_add_cancel, zero_add] using hz0.add_const y
  by_contra h
  have hnot : ¬ Tendsto (fun n => ‖z n‖) atTop (𝓝 0) := fun h' =>
    h (tendsto_zero_iff_norm_tendsto_zero.mpr h')
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, h⟩ := hnot
  choose k hk hsmall using h
  have hlower (n : ℕ) : ε ≤ ‖z (k n)‖ := by
    simpa only [dist_zero_right, norm_norm] using hsmall n
  let u := fun n => ‖z (k n)‖⁻¹ • z (k n)
  have hpos n : 0 < ‖z (k n)‖ := hε.trans_le (hlower n)
  have hu n : ‖u n‖ = 1 := by simp [u, norm_smul, (hpos n).ne']
  have hweak (f : Dual ℝ X) : Tendsto (fun n => f (u n)) atTop (𝓝 0) := by
    have hf := (hz f).comp (tendsto_atTop_mono hk tendsto_id)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun n => ε⁻¹ * ‖f (z (k n))‖) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, norm_zero, mul_zero] using (hf.norm.const_mul ε⁻¹)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    change ‖f (‖z (k n)‖⁻¹ • z (k n))‖ ≤ _
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hpos n)]
    gcongr
    exact hlower n
  exact no_normalized_weak_null hθ₀ hθ U hU hdense hfinite hstep u hu hweak

theorem extend_on_sum {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    {P Q : Submodule ℝ X} (C : Z →ₗ[ℝ] X) (hQ : Q = P ⊔ LinearMap.range C)
    (f : Dual ℝ X) (p : Z →ₗ[ℝ] ℝ)
    (hbound : ∀ x ∈ P, ∀ z, ‖f x + p z‖ ≤ ‖x + C z‖) :
    ∃ F : Dual ℝ X, ‖F‖ ≤ 1 ∧ ∀ x ∈ P, ∀ z, F (x + C z) = f x + p z := by
  let S : P × Z →ₗ[ℝ] X := P.subtype.coprod C
  have hmem (xz : P × Z) : S xz ∈ Q := by
    rw [hQ, Submodule.mem_sup]
    exact ⟨xz.1.val, xz.1.prop, C xz.2, ⟨xz.2,rfl⟩, rfl⟩
  let L := S.codRestrict Q hmem
  have hsurj : Function.Surjective L := by
    intro y
    have hy : y.val ∈ P ⊔ LinearMap.range C := hQ.le y.prop
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨x, hx, _, ⟨z,rfl⟩, heq⟩
    exact ⟨(⟨x,hx⟩,z), Subtype.ext heq⟩
  let G := (f.toLinearMap.comp P.subtype).coprod p
  have hG (xz : P × Z) : ‖G xz‖ ≤ ‖L xz‖ := hbound xz.1.val xz.1.prop xz.2
  have hker : LinearMap.ker L ≤ LinearMap.ker G := by
    intro x hx
    have hk := hG x
    rw [LinearMap.mem_ker.mp hx, norm_zero] at hk
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp hk)
  let K := (LinearMap.ker L).liftQ G hker
  let M := K.comp (L.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hM (xz : P × Z) : M (L xz) = G xz := by simp [M, K]
  have hMbound (y : Q) : ‖M y‖ ≤ 1 * ‖y‖ := by
    obtain ⟨xz,rfl⟩ := hsurj y
    simpa only [hM, one_mul] using hG xz
  let Mc := M.mkContinuous 1 hMbound
  obtain ⟨F, hF, hn⟩ := exists_extension_norm_eq Q Mc
  refine ⟨F, hn.trans_le (M.mkContinuous_norm_le zero_le_one hMbound), ?_⟩
  intro x hx z
  exact (hF (L (⟨x,hx⟩, z))).trans (hM (⟨x,hx⟩, z))

private theorem hilbert_extensionStep {θ : ℝ} (hθ : 0 ≤ θ) {d : ℕ}
    {P Q : Submodule ℝ X} (J : Hilb ℝ d →L[ℝ] X)
    (hQ : Q = P ⊔ LinearMap.range J.toLinearMap)
    (hn : ∀ x ∈ P, ∀ h, ‖x + J h‖ = ‖x‖ + ‖h‖) : ExtensionStep θ P Q := by
  intro f hf
  obtain ⟨F, hF, H⟩ := extend_on_sum J.toLinearMap hQ f 0 fun x hx z => by
    simpa only [LinearMap.zero_apply, add_zero, ContinuousLinearMap.coe_coe, hn x hx z]
      using (unitBoundOn_of_opNorm P f hf x hx).trans (le_add_of_nonneg_right (norm_nonneg z))
  have agree (x : X) (hx : x ∈ P) : F x = f x := by simpa using H x hx 0
  refine ⟨F, hF, agree, ?_⟩
  intro g a hg ha hb w hw
  rw [hQ, Submodule.mem_sup] at hw
  rcases hw with ⟨x, hx, _, ⟨z,rfl⟩, rfl⟩
  have Fcoord : F (J z) = 0 := by simpa using H 0 P.zero_mem z
  have hcoord : ‖(F + a • g) (J z)‖ ≤ ‖z‖ := by
    have hJ : ‖J z‖ = ‖z‖ := by simpa using hn 0 P.zero_mem z
    change ‖F (J z) + a * g (J z)‖ ≤ _
    rw [Fcoord, zero_add, norm_mul, Real.norm_eq_abs a]
    calc
      |a| * ‖g (J z)‖ ≤ |a| * ‖J z‖ := mul_le_mul_of_nonneg_left
        ((g.le_of_opNorm_le hg (J z)).trans_eq (one_mul _)) (abs_nonneg _)
      _ ≤ ‖z‖ := by rw [hJ]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  rw [ContinuousLinearMap.coe_coe, map_add, hn x hx z]
  exact (norm_add_le _ _).trans (add_le_add (by simpa [agree x hx] using hb x hx) hcoord)

theorem quotient_bound {d : ℕ} {b : ACBlock d} {η : ℝ}
    {P : Submodule ℝ X} {D : Hilb ℝ d →L[ℝ] X} (C : Coordinates b.N →ₗ[ℝ] X)
    (hD : ∀ h, D h ∈ P)
    (hC : ∀ v ∈ b.V, C v = η • D (b.adjoint v))
    (hn : ∀ x ∈ P, ∀ y, ‖x + C y‖ =
      ⨅ v : b.V, ‖x - η • D (b.adjoint v.val)‖ + meanL1 (y + v.val))
    (f : Dual ℝ X) (hf : UnitBoundOn P f)
    (p : Coordinates b.N →ₗ[ℝ] ℝ)
    (hp : ∀ y, ‖p y‖ ≤ meanL1 y)
    (hcompat : ∀ v ∈ b.V, p v = f (C v)) :
    ∀ x ∈ P, ∀ y, ‖f x + p y‖ ≤ ‖x + C y‖ := by
  intro x hx y
  rw [hn x hx]
  apply le_ciInf
  intro v
  have hv : C v.val ∈ P := by rw [hC _ v.prop]; exact P.smul_mem _ (hD _)
  rw [← hC _ v.prop]
  have hf' := hf (x - C v.val) (P.sub_mem hx hv)
  have hp' := hp (y + v.val)
  calc
    ‖f x + p y‖ = ‖f (x - C v.val) + p (y + v.val)‖ := by
      rw [map_sub, map_add, hcompat _ v.prop]
      congr 1
      ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hf' hp')

private theorem quotient_extensionStep {d : ℕ} {b : ACBlock d} {η θ : ℝ}
    {P Q : Submodule ℝ X} {D : Hilb ℝ d →L[ℝ] X}
    (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hstep : QuotientStep η b D P Q)
    (hsmall : ∀ v ∈ b.V, ‖η • D (b.adjoint v)‖ ≤ θ * meanL1 v) :
    ExtensionStep θ P Q := by
  rcases hstep with ⟨_, hD, C, hQ, hC, hn⟩
  intro f hf
  let p₀ : b.V →ₗ[ℝ] ℝ := (f.toLinearMap.comp C).comp b.V.subtype
  let μ := meanL1Seminorm b.N
  let s : Seminorm ℝ (Coordinates b.N) := Seminorm.of (fun y => θ * μ y)
    (fun x y => (mul_le_mul_of_nonneg_left (map_add_le_add μ x y) hθ₀).trans_eq (mul_add _ _ _))
    (fun a x => by rw [map_smul_eq_mul]; ring)
  have hp₀ (v : b.V) : p₀ v ≤ s v.val := by
    change f (C v.val) ≤ θ * meanL1 v.val
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, hC v.val v.prop]
    exact ((f.le_of_opNorm_le hf _).trans_eq (one_mul _)).trans (hsmall v.val v.prop)
  obtain ⟨p, hp, hpbound⟩ := Module.Dual.exists_extension_of_le_seminorm_real b.V p₀ hp₀
  have hpnorm (y : Coordinates b.N) : ‖p y‖ ≤ θ * meanL1 y := by
    rw [Real.norm_eq_abs]
    exact hpbound y
  have hpcompat (v : Coordinates b.N) (hv : v ∈ b.V) : p v = f (C v) := hp ⟨v,hv⟩
  have hCnorm (y : Coordinates b.N) : ‖C y‖ ≤ meanL1 y := by
    have h := hn 0 P.zero_mem y
    rw [zero_add] at h
    rw [h]
    have hlow : BddBelow (Set.range (fun v : b.V => ‖(0 : X) - η • D (b.adjoint v.val)‖ +
        meanL1 (y + v.val))) := ⟨0, Set.forall_mem_range.mpr (fun _ => by
          exact add_nonneg (norm_nonneg _) (meanL1_nonneg _))⟩
    have hadj : b.adjoint (0 : Coordinates b.N) = 0 := by simp [ACBlock.adjoint]
    simpa [hadj] using ciInf_le hlow (0 : b.V)
  obtain ⟨F, hF, hFval⟩ := extend_on_sum C hQ f p
    (quotient_bound C hD hC hn f (unitBoundOn_of_opNorm P f hf) p
      (fun y => (hpnorm y).trans (mul_le_of_le_one_left (meanL1_nonneg _) hθ.le)) hpcompat)
  refine ⟨F, hF, (fun x hx => by simpa using hFval x hx 0), ?_⟩
  intro g a hg ha hperturb w hw
  rw [hQ, Submodule.mem_sup] at hw
  rcases hw with ⟨x, hx, _, ⟨z,rfl⟩, rfl⟩
  let p' : Coordinates b.N →ₗ[ℝ] ℝ := p + a • (g.toLinearMap.comp C)
  have hp'norm (y : Coordinates b.N) : ‖p' y‖ ≤ meanL1 y := by
    change ‖p y + a * g (C y)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_eq_abs a]
    have hg' := ((g.le_of_opNorm_le hg (C y)).trans_eq (one_mul _)).trans (hCnorm y)
    calc
      ‖p y‖ + |a| * ‖g (C y)‖ ≤ θ * meanL1 y + (1 - θ) * meanL1 y :=
        add_le_add (hpnorm y) (mul_le_mul ha hg' (norm_nonneg _) (by linarith))
      _ = _ := by ring
  have hp'compat (v : Coordinates b.N) (hv : v ∈ b.V) :
      p' v = (f + a • g) (C v) := by
    change p v + a * g (C v) = f (C v) + a * g (C v)
    rw [hpcompat v hv]
  have hresult := quotient_bound C hD hC hn (f + a • g) hperturb p' hp'norm hp'compat x hx z
  change ‖f x + a * g x + (p z + a * g (C z))‖ ≤ _ at hresult
  change ‖F (x + C z) + a * g (x + C z)‖ ≤ _
  rw [hFval x hx z, map_add]
  convert hresult using 2
  ring

theorem lemma31 : ScalarPlusNuclear.Lemma31 := by
  intro r X _ _ _ c
  let θ := 2 * c.η / r.κ
  have hθ₀ : 0 ≤ θ := div_nonneg (mul_nonneg (by norm_num) c.η_pos.le) r.κ_pos.le
  have hθ : θ < 1 := by
    have hm : 0 ≤ r.M := zero_le_one.trans r.M_ge
    have hsmall : (1 + r.M) * θ ≤ 1 / 2 := c.small
    nlinarith [mul_nonneg hm hθ₀]
  refine schur_of_extensionSteps hθ₀ hθ (constructionChain c) (constructionChain_monotone c)
    (constructionChain_dense c) (constructionChain_finite c) ?_
  intro n
  rcases constructionChain_step c n with ⟨_, J, hQ, hn⟩ | ⟨_, b, D, hb, hq⟩
  · exact hilbert_extensionStep hθ₀ J hQ hn
  · refine quotient_extensionStep hθ₀ hθ hq ?_
    intro v hv
    have hA := adjoint_le_meanL1_div b hb r.κ_pos hv
    have hD : ‖D (b.adjoint v)‖ ≤ 2 * ‖b.adjoint v‖ := D.le_of_opNorm_le hq.1 _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos c.η_pos]
    calc
      c.η * ‖D (b.adjoint v)‖ ≤ c.η * (2 * (meanL1 v / r.κ)) :=
        mul_le_mul_of_nonneg_left (hD.trans (mul_le_mul_of_nonneg_left hA (by norm_num))) c.η_pos.le
      _ = θ * meanL1 v := by unfold θ; ring

end ScalarPlusNuclear.Proofs