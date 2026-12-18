import ScalarPlusNuclear.Proofs.CyclicSpectrum
import ScalarPlusNuclear.Proofs.HilbertSum
import ScalarPlusNuclear.Proofs.NuclearHilbertFactorization

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private abbrev HSeq (𝕜 : Type) [RCLike 𝕜] := ScalarL2 𝕜 ℕ

private def hSeqBasis : HilbertBasis ℕ 𝕜 (HSeq 𝕜) := default

private def HilbertColumnCondition {G : Type} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    (A : X →L[𝕜] G) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (ι : Type) (b : HilbertBasis ι 𝕜 H) (D : H →L[𝕜] X), Summable fun i => ‖A (D (b i))‖ ^ 2

private structure HilbertChain (T : Operators 𝕜 X) (k : ℕ) where
  H : Type
  [hn : NormedAddCommGroup H]
  [hi : InnerProductSpace 𝕜 H]
  [hc : CompleteSpace H]
  ι : Type
  b : HilbertBasis ι 𝕜 H
  A : X →L[𝕜] H
  B : H →L[𝕜] X
  R : List (Operators 𝕜 H)
  length_eq : R.length = k
  column_A : HilbertColumnCondition A
  summable_R : ∀ V ∈ R, Summable fun i => ‖V (b i)‖ ^ 2
  eq_comp : B.comp (R.prod.comp A) = T

attribute [local instance] HilbertChain.hn HilbertChain.hi HilbertChain.hc

private theorem monomial_hilbert_chain [CompleteSpace X] (U : Operators 𝕜 X)
    (L : List (Operators 𝕜 X)) (hL : ∀ V ∈ U :: L, IsNuclear V) :
    ∃ (A : X →L[𝕜] HSeq 𝕜) (B : HSeq 𝕜 →L[𝕜] X) (R : List (Operators 𝕜 (HSeq 𝕜))),
      R.length = L.length ∧ HilbertColumnCondition A ∧
      (∀ V ∈ R, Summable fun i => ‖V (hSeqBasis i)‖ ^ 2) ∧ B.comp (R.prod.comp A) = (U :: L).prod := by
  induction L generalizing U with
  | nil =>
    obtain ⟨A, B, hB, hA⟩ := nuclear_hilbert_factorization (hL U (List.mem_cons_self ..))
    refine ⟨A, B, [], rfl, hA, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
    simpa only [List.prod_nil, List.prod_cons, mul_one] using
      (show B.comp ((1 : Operators 𝕜 (HSeq 𝕜)).comp A) = U from hB)
  | cons V L ih =>
    obtain ⟨Au, Bu, hu, hAu⟩ := nuclear_hilbert_factorization (hL U (List.mem_cons_self ..))
    obtain ⟨A, B, R, hr, ha, hb, heq⟩ := ih V (fun W hw => hL W (List.mem_cons_of_mem U hw))
    refine ⟨A, Bu, Au.comp B :: R, by simp [hr], ha, ?_, ?_⟩
    · intro W hW
      rcases List.mem_cons.mp hW with rfl | hR
      · exact hAu (HSeq 𝕜) ℕ hSeqBasis B
      · exact hb W hR
    · change Bu.comp ((Au.comp B * R.prod).comp A) = U * (V :: L).prod
      rw [← heq, ← hu]
      rfl

section Blocks

variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

private def powerBlock (U : Operators 𝕜 H) (V : Operators 𝕜 G) : Operators 𝕜 (WithLp 2 (H × G)) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 H G).symm.toContinuousLinearMap.comp
    ((U.comp (WithLp.fstL 2 𝕜 H G)).prod (V.comp (WithLp.sndL 2 𝕜 H G)))

private theorem powerBlock_apply (U : Operators 𝕜 H) (V : Operators 𝕜 G) (x : WithLp 2 (H × G)) :
    powerBlock U V x = WithLp.toLp 2 (U x.fst, V x.snd) := rfl

private theorem powerBlock_prod (R : List (Operators 𝕜 H)) (S : List (Operators 𝕜 G))
    (h : R.length = S.length) : (List.zipWith powerBlock R S).prod = powerBlock R.prod S.prod := by
  induction R generalizing S with
  | nil =>
    cases S with
    | nil => rfl
    | cons V S => simp at h
  | cons U R ih =>
    cases S with
    | nil => simp at h
    | cons V S =>
      simp only [List.length_cons, Nat.succ_inj] at h
      simp only [List.zipWith_cons_cons, List.prod_cons, ih S h]
      rfl

variable [CompleteSpace H] [CompleteSpace G]

private theorem powerBlock_summable {ι κ : Type} (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis κ 𝕜 G)
    (U : Operators 𝕜 H) (V : Operators 𝕜 G)
    (hU : Summable fun i => ‖U (b i)‖ ^ 2) (hV : Summable fun j => ‖V (c j)‖ ^ 2) :
    Summable fun k => ‖powerBlock U V (hilbertBasisSum b c k)‖ ^ 2 := by
  apply Summable.sum
  · simpa [Function.comp_def, powerBlock_apply, WithLp.prod_norm_sq_eq_of_L2] using hU
  · simpa [Function.comp_def, powerBlock_apply, WithLp.prod_norm_sq_eq_of_L2] using hV

private theorem square_summable_zipWith {ι κ : Type} (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis κ 𝕜 G)
    (R : List (Operators 𝕜 H)) (S : List (Operators 𝕜 G))
    (hR : ∀ U ∈ R, Summable fun i => ‖U (b i)‖ ^ 2)
    (hS : ∀ V ∈ S, Summable fun j => ‖V (c j)‖ ^ 2) :
    ∀ W ∈ List.zipWith powerBlock R S, Summable fun k => ‖W (hilbertBasisSum b c k)‖ ^ 2 := by
  induction R generalizing S with
  | nil => simp
  | cons U R ih =>
    cases S with
    | nil => simp
    | cons V S =>
      intro W hW
      rw [List.zipWith_cons_cons, List.mem_cons] at hW
      rcases hW with rfl | hW
      · exact powerBlock_summable b c U V
          (hR U (List.mem_cons_self ..)) (hS V (List.mem_cons_self ..))
      · exact ih S (fun T hT => hR T (List.mem_cons_of_mem _ hT))
          (fun T hT => hS T (List.mem_cons_of_mem _ hT)) W hW

end Blocks

private def HilbertChain.add {T S : Operators 𝕜 X} {k : ℕ}
    (u : HilbertChain T k) (v : HilbertChain S k) : HilbertChain (T + S) k := by
  let H := WithLp 2 (u.H × v.H)
  let A : X →L[𝕜] H := (WithLp.prodContinuousLinearEquiv 2 𝕜 u.H v.H).symm.toContinuousLinearMap.comp
    (u.A.prod v.A)
  let B : H →L[𝕜] X := u.B.comp (WithLp.fstL 2 𝕜 u.H v.H) + v.B.comp (WithLp.sndL 2 𝕜 u.H v.H)
  have hA (x : X) : ‖A x‖ ^ 2 = ‖u.A x‖ ^ 2 + ‖v.A x‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  refine {
    H := H
    ι := Sum u.ι v.ι
    b := hilbertBasisSum u.b v.b
    A := A
    B := B
    R := List.zipWith powerBlock u.R v.R
    length_eq := by simp [List.length_zipWith, u.length_eq, v.length_eq]
    column_A := ?_
    summable_R := square_summable_zipWith u.b v.b u.R v.R u.summable_R v.summable_R
    eq_comp := ?_ }
  · intro K _ _ _ J b D
    change Summable (fun i => ‖A (D (b i))‖ ^ 2)
    simpa only [hA] using (u.column_A K J b D).add (v.column_A K J b D)
  · rw [powerBlock_prod u.R v.R (u.length_eq.trans v.length_eq.symm)]
    apply ContinuousLinearMap.ext
    intro x
    have hu := DFunLike.congr_fun u.eq_comp x
    have hv := DFunLike.congr_fun v.eq_comp x
    change u.B (u.R.prod (u.A x)) + v.B (v.R.prod (v.A x)) = T x + S x
    exact congrArg₂ (· + ·) hu hv

private def HilbertChain.smul {T : Operators 𝕜 X} {k : ℕ} (u : HilbertChain T k) (a : 𝕜) :
    HilbertChain (a • T) k :=
  { u with B := a • u.B
           eq_comp := ContinuousLinearMap.ext fun x => congrArg (a • ·) (DFunLike.congr_fun u.eq_comp x) }

private def hilbertChainZero (k : ℕ) : HilbertChain (0 : Operators 𝕜 X) k :=
  { H := HSeq 𝕜
    ι := ℕ
    b := hSeqBasis
    A := 0
    B := 0
    R := List.replicate k 0
    length_eq := List.length_replicate ..
    column_A := by unfold HilbertColumnCondition; intros; simp
    summable_R := by
      intro V hV
      rw [(List.mem_replicate.mp hV).2]
      simp
    eq_comp := by simp }

private theorem algebraicPower_hilbertChain [CompleteSpace X] (r : ℕ) (hr : 0 < r)
    {T : Operators 𝕜 X} (hT : T ∈ AlgebraicPower IsNuclear r) :
    Nonempty (HilbertChain T (r - 1)) := by
  unfold AlgebraicPower at hT
  induction hT using Submodule.span_induction with
  | mem S hS =>
    obtain ⟨L, hL, hN, rfl⟩ := hS
    obtain _ | ⟨U, L⟩ := L
    · simp at hL; omega
    obtain ⟨A, B, R, hlen, hA, hR, heq⟩ := monomial_hilbert_chain U L hN
    exact ⟨{
      H := HSeq 𝕜
      ι := ℕ
      b := hSeqBasis
      A := A
      B := B
      R := R
      length_eq := by simp only [List.length_cons] at hL; omega
      column_A := hA
      summable_R := hR
      eq_comp := heq }⟩
  | zero => exact ⟨hilbertChainZero _⟩
  | add U V _ _ hU hV => exact ⟨hU.some.add hV.some⟩
  | smul a U _ hU => exact ⟨hU.some.smul a⟩

/-- A Hilbert product with the same nonzero spectral summability as the modeled operator. -/
structure NuclearPowerHilbertModel {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : Operators ℂ X) (r : ℕ) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  ι : Type
  b : HilbertBasis ι ℂ H
  R : List (Operators ℂ H)
  length_eq : R.length = r
  squareSummable : ∀ S ∈ R, Summable fun i => ‖S (b i)‖ ^ 2
  eigenvalues_iff : ∀ p : ℝ, EigenvaluesInLp T.toLinearMap p ↔ EigenvaluesInLp R.prod.toLinearMap p

theorem nuclearPower_hilbertModel {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (r : ℕ) (hr : 0 < r) {T : Operators ℂ X}
    (hT : T ∈ AlgebraicPower IsNuclear r) : Nonempty (NuclearPowerHilbertModel T r) := by
  obtain ⟨d⟩ := algebraicPower_hilbertChain r hr hT
  let S := d.A.comp d.B
  have hS : Summable fun i => ‖S (d.b i)‖ ^ 2 := d.column_A d.H d.ι d.b d.B
  refine ⟨{
    H := d.H
    ι := d.ι
    b := d.b
    R := d.R ++ [S]
    length_eq := by simp [d.length_eq]; omega
    squareSummable := ?_
    eigenvalues_iff := ?_ }⟩
  · intro V hV
    rcases List.mem_append.mp hV with h | h
    · exact d.summable_R V h
    · simpa only [List.mem_singleton.mp h] using hS
  · intro p
    have h := (eigenvaluesInLp_cyclic (d.R.prod.comp d.A).toLinearMap d.B.toLinearMap p)
    have h₁ : d.B.toLinearMap.comp (d.R.prod.comp d.A).toLinearMap = T.toLinearMap := by
      rw [← ContinuousLinearMap.toLinearMap_comp, d.eq_comp]
    have h₂ : (d.R.prod.comp d.A).toLinearMap.comp d.B.toLinearMap = (d.R ++ [S]).prod.toLinearMap := by
      rw [List.prod_append, List.prod_singleton]
      rfl
    rwa [h₁, h₂] at h

/-- The remaining Hilbert product estimate in the reduction of Lemma 9.2. -/
def HilbertProductSpectrumEstimate : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : Type) (b : HilbertBasis ι ℂ H) (r : ℕ) (_ : 0 < r) (R : List (Operators ℂ H)),
    R.length = r → (∀ S ∈ R, Summable fun i => ‖S (b i)‖ ^ 2) →
    EigenvaluesInLp R.prod.toLinearMap (2 / (r : ℝ))

attribute [local instance] NuclearPowerHilbertModel.normed NuclearPowerHilbertModel.inner
  NuclearPowerHilbertModel.complete

theorem lemma92_of_hilbertProductSpectrumEstimate (h : HilbertProductSpectrumEstimate) :
    ScalarPlusNuclear.Lemma92 := by
  intro E _ _ _ r hr T hT
  obtain ⟨d⟩ := nuclearPower_hilbertModel r hr hT
  exact (d.eigenvalues_iff _).2 (h d.H d.ι d.b r hr d.R d.length_eq d.squareSummable)

end ScalarPlusNuclear.Proofs
