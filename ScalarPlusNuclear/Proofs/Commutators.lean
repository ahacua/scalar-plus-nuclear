import ScalarPlusNuclear.Proofs.FiniteRankCommutators
import ScalarPlusNuclear.Proofs.FiniteRankHilbertTrace
import ScalarPlusNuclear.Proofs.HilbertSum
import ScalarPlusNuclear.Proofs.InvariantTrace
import ScalarPlusNuclear.Proofs.NuclearHilbertFactorization

noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private structure TraceFactorization (T : Operators 𝕜 X) (s : 𝕜) where
  H : Type
  G : Type
  [hng : NormedAddCommGroup H]
  [hip : InnerProductSpace 𝕜 H]
  [hc : CompleteSpace H]
  [gng : NormedAddCommGroup G]
  [gip : InnerProductSpace 𝕜 G]
  [gc : CompleteSpace G]
  ι : Type
  κ : Type
  b : HilbertBasis ι 𝕜 H
  c : HilbertBasis κ 𝕜 G
  P : H →L[𝕜] X
  A : G →L[𝕜] H
  C : X →L[𝕜] G
  eq_comp : P.comp (A.comp C) = T
  summable_A : Summable fun j => ‖A (c j)‖ ^ 2
  summable_C : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (J : Type) (d : HilbertBasis J 𝕜 K) (D : K →L[𝕜] X), Summable fun i => ‖C (D (d i))‖ ^ 2
  trace_eq : (∑' i, ⟪b i, A (C (P (b i)))⟫_𝕜) = s

attribute [local instance] TraceFactorization.hng TraceFactorization.hip TraceFactorization.hc
  TraceFactorization.gng TraceFactorization.gip TraceFactorization.gc

private theorem TraceFactorization.finiteRankTrace_eq {T : Operators 𝕜 X} {s : 𝕜}
    (d : TraceFactorization T s) (hT : IsFiniteRank T) : FiniteRankTrace T hT = s := by
  have hPQ := d.eq_comp.symm ▸ hT
  have h := finiteRankTrace_eq_hilbert_diagonal_of_comp d.b d.c d.P (d.A.comp d.C) d.A
    (d.C.comp d.P) d.summable_A (d.summable_C d.H d.ι d.b d.P) hPQ rfl
  have htEq {U V : Operators 𝕜 X} (hu : IsFiniteRank U) (hv : IsFiniteRank V) (h : U = V) :
      FiniteRankTrace U hu = FiniteRankTrace V hv := by subst V; rfl
  exact (htEq hT hPQ d.eq_comp.symm).trans (h.trans d.trace_eq)

private def pairIntoL2 {H G E : Type} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (U : E →L[𝕜] H) (V : E →L[𝕜] G) : E →L[𝕜] WithLp 2 (H × G) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 H G).symm.toContinuousLinearMap.comp (U.prod V)

private def TraceFactorization.add {S T : Operators 𝕜 X} {s t : 𝕜}
    (u : TraceFactorization S s) (v : TraceFactorization T t) : TraceFactorization (S + T) (s + t) := by
  let H := WithLp 2 (u.H × v.H)
  let G := WithLp 2 (u.G × v.G)
  let h₁ := WithLp.fstL 2 𝕜 u.H v.H
  let h₂ := WithLp.sndL 2 𝕜 u.H v.H
  let g₁ := WithLp.fstL 2 𝕜 u.G v.G
  let g₂ := WithLp.sndL 2 𝕜 u.G v.G
  let P : H →L[𝕜] X := u.P.comp h₁ + v.P.comp h₂
  let A : G →L[𝕜] H := pairIntoL2 (u.A.comp g₁) (v.A.comp g₂)
  let C : X →L[𝕜] G := pairIntoL2 u.C v.C
  let b := hilbertBasisSum u.b v.b
  let c := hilbertBasisSum u.c v.c
  have hPinl (x : u.H) : P (WithLp.toLp 2 (x, 0)) = u.P x := by
    change u.P x + v.P 0 = u.P x
    simp
  have hPinr (x : v.H) : P (WithLp.toLp 2 (0, x)) = v.P x := by
    change u.P 0 + v.P x = v.P x
    simp
  have hAinl (x : u.G) : A (WithLp.toLp 2 (x, 0)) = WithLp.toLp 2 (u.A x, 0) := by
    change WithLp.toLp 2 (u.A x, v.A 0) = WithLp.toLp 2 (u.A x, 0)
    rw [map_zero]
  have hAinr (x : v.G) : A (WithLp.toLp 2 (0, x)) = WithLp.toLp 2 (0, v.A x) := by
    change WithLp.toLp 2 (u.A 0, v.A x) = WithLp.toLp 2 (0, v.A x)
    rw [map_zero]
  have hnorm_inl (x : u.H) : ‖(WithLp.toLp 2 (x, 0) : H)‖ ^ 2 = ‖x‖ ^ 2 := by
    exact congrArg (fun r : ℝ => r ^ 2) (WithLp.norm_toLp_fst 2 u.H v.H x)
  have hnorm_inr (x : v.H) : ‖(WithLp.toLp 2 (0, x) : H)‖ ^ 2 = ‖x‖ ^ 2 := by
    exact congrArg (fun r : ℝ => r ^ 2) (WithLp.norm_toLp_snd 2 u.H v.H x)
  have hCnorm (x : X) : ‖C x‖ ^ 2 = ‖u.C x‖ ^ 2 + ‖v.C x‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  have hAC (x : X) : A (C x) = WithLp.toLp 2 (u.A (u.C x), v.A (v.C x)) := rfl
  refine {
    H := H
    G := G
    ι := Sum u.ι v.ι
    κ := Sum u.κ v.κ
    b := b
    c := c
    P := P
    A := A
    C := C
    eq_comp := ?_
    summable_A := ?_
    summable_C := ?_
    trace_eq := ?_ }
  · apply ContinuousLinearMap.ext
    intro x
    have hu := DFunLike.congr_fun u.eq_comp x
    have hv := DFunLike.congr_fun v.eq_comp x
    change u.P (u.A (u.C x)) + v.P (v.A (v.C x)) = S x + T x
    exact congrArg₂ (· + ·) hu hv
  · apply Summable.sum (fun i => ‖A (c i)‖ ^ 2)
    · change Summable (fun i => ‖A (hilbertBasisSum u.c v.c (Sum.inl i))‖ ^ 2)
      simpa only [hilbertBasisSum_inl, hAinl, hnorm_inl] using u.summable_A
    · change Summable (fun i => ‖A (hilbertBasisSum u.c v.c (Sum.inr i))‖ ^ 2)
      simpa only [hilbertBasisSum_inr, hAinr, hnorm_inr] using v.summable_A
  · intro K _ _ _ J d D
    change Summable (fun i => ‖C (D (d i))‖ ^ 2)
    simpa only [hCnorm] using
      (u.summable_C K J d D).add (v.summable_C K J d D)
  · let z i := ⟪b i, A (C (P (b i)))⟫_𝕜
    have hu := ((hilbertSchmidt_diagonal_trace_cycle u.b u.c u.A (u.C.comp u.P)
      u.summable_A (u.summable_C u.H u.ι u.b u.P)).1.of_norm).hasSum
    have hv := ((hilbertSchmidt_diagonal_trace_cycle v.b v.c v.A (v.C.comp v.P)
      v.summable_A (v.summable_C v.H v.ι v.b v.P)).1.of_norm).hasSum
    simp only [ContinuousLinearMap.comp_apply, u.trace_eq] at hu
    simp only [ContinuousLinearMap.comp_apply, v.trace_eq] at hv
    have hz_inl (i : u.ι) : z (Sum.inl i) = ⟪u.b i, u.A (u.C (u.P (u.b i)))⟫_𝕜 := by
      change ⟪hilbertBasisSum u.b v.b (Sum.inl i), A (C (P (hilbertBasisSum u.b v.b (Sum.inl i))))⟫_𝕜 = _
      simp [hPinl, hAC]
    have hz_inr (i : v.ι) : z (Sum.inr i) = ⟪v.b i, v.A (v.C (v.P (v.b i)))⟫_𝕜 := by
      change ⟪hilbertBasisSum u.b v.b (Sum.inr i), A (C (P (hilbertBasisSum u.b v.b (Sum.inr i))))⟫_𝕜 = _
      simp [hPinr, hAC]
    have hinl : HasSum (z ∘ Sum.inl) s := by
      simpa only [Function.comp_def, hz_inl] using hu
    have hinr : HasSum (z ∘ Sum.inr) t := by
      simpa only [Function.comp_def, hz_inr] using hv
    exact (hinl.sum hinr).tsum_eq

private def TraceFactorization.neg {T : Operators 𝕜 X} {t : 𝕜} (u : TraceFactorization T t) :
    TraceFactorization (-T) (-t) :=
  { u with
    P := -u.P
    eq_comp := by
      apply ContinuousLinearMap.ext
      intro x
      exact congrArg Neg.neg (DFunLike.congr_fun u.eq_comp x)
    trace_eq := by simp only [neg_apply, map_neg, inner_neg_right, tsum_neg, u.trace_eq] }

private def l2Basis : HilbertBasis ℕ 𝕜 (ScalarL2 𝕜 ℕ) := default

private theorem traceFactorization_product [CompleteSpace X] (U V : Operators 𝕜 X)
    (hU : IsNuclear U) (hV : IsNuclear V) : ∃ s, Nonempty (TraceFactorization (U * V) s) := by
  obtain ⟨Au, Bu, hUeq, hAu⟩ := nuclear_hilbert_factorization hU
  obtain ⟨Av, Bv, hVeq, hAv⟩ := nuclear_hilbert_factorization hV
  let H := ScalarL2 𝕜 ℕ
  let b : HilbertBasis ℕ 𝕜 H := l2Basis
  let AuBv := Au.comp Bv
  let s : 𝕜 := ∑' i, ⟪b i, AuBv (Av (Bu (b i)))⟫_𝕜
  let model : TraceFactorization (U * V) s :=
    { H := H, G := H, ι := ℕ, κ := ℕ, b := b, c := b, P := Bu, A := AuBv, C := Av,
      summable_A := hAu H ℕ b Bv, summable_C := hAv, trace_eq := rfl,
      eq_comp := by rw [← hUeq, ← hVeq]; rfl }
  exact ⟨s, ⟨model⟩⟩

private def TraceFactorization.smul {T : Operators 𝕜 X} {s : 𝕜} (u : TraceFactorization T s)
    (a : 𝕜) : TraceFactorization (a • T) (a * s) :=
  { u with
    P := a • u.P
    eq_comp := by
      ext x
      exact congrArg (a • ·) (DFunLike.congr_fun u.eq_comp x)
    trace_eq := by simp only [smul_apply, map_smul, inner_smul_right, tsum_mul_left, u.trace_eq] }

/-- Finite sums of products of two nuclear operators have uniformly bounded invariant traces. -/
theorem invariantTraceBounded_of_mem_compactSquare [CompleteSpace X] (hX : SectionNineHypotheses 𝕜 X)
    {T : Operators 𝕜 X} (hT : T ∈ CompactPower 𝕜 X 2) : InvariantTraceBounded T := by
  let F : Submodule 𝕜 (Operators 𝕜 X) := {
    carrier := {S | ∃ s, Nonempty (TraceFactorization S s)}
    zero_mem' := by
      have hzero : IsNuclear (0 : Operators 𝕜 X) := ⟨0, 0, by simp [Represents]⟩
      change ∃ s, Nonempty (TraceFactorization (0 : Operators 𝕜 X) s)
      simpa only [zero_mul] using traceFactorization_product 0 0 hzero hzero
    add_mem' := by
      rintro U V ⟨u, ⟨hu⟩⟩ ⟨v, ⟨hv⟩⟩
      exact ⟨u + v, ⟨hu.add hv⟩⟩
    smul_mem' := by
      rintro a U ⟨s, ⟨hs⟩⟩
      exact ⟨a * s, ⟨hs.smul a⟩⟩ }
  have hF : CompactPower 𝕜 X 2 ≤ F := by
    apply Submodule.span_le.mpr
    rintro S ⟨L, hlen, hall, hprod⟩
    obtain ⟨U, V, rfl⟩ : ∃ U V, L = [U, V] := by
      match L with
      | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
      | [U, V] => exact ⟨U, V, rfl⟩
    rw [← hprod, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    exact traceFactorization_product U V (isCompactOperator_isNuclear hX (hall U (by simp)))
      (isCompactOperator_isNuclear hX (hall V (by simp)))
  obtain ⟨s, ⟨D⟩⟩ := hF hT
  rw [← D.eq_comp]
  exact invariantTraceBounded_of_hilbertFactorization D.b D.c D.P D.A D.C
    D.summable_A (D.summable_C D.H D.ι D.b D.P)

private theorem traceFactorization_commutator [CompleteSpace X] (U V : Operators 𝕜 X)
    (hU : IsNuclear U) (hV : IsNuclear V) : Nonempty (TraceFactorization (U * V - V * U) 0) := by
  obtain ⟨Au, Bu, hUeq, hAu⟩ := nuclear_hilbert_factorization hU
  obtain ⟨Av, Bv, hVeq, hAv⟩ := nuclear_hilbert_factorization hV
  let H := ScalarL2 𝕜 ℕ
  let b : HilbertBasis ℕ 𝕜 H := l2Basis
  let AuBv := Au.comp Bv
  let AvBu := Av.comp Bu
  have hu : Summable fun i => ‖AuBv (b i)‖ ^ 2 := hAu H ℕ b Bv
  have hv : Summable fun i => ‖AvBu (b i)‖ ^ 2 := hAv H ℕ b Bu
  let t : 𝕜 := ∑' i, ⟪b i, AuBv (AvBu (b i))⟫_𝕜
  have ht : (∑' i, ⟪b i, AvBu (AuBv (b i))⟫_𝕜) = t :=
    (hilbertSchmidt_diagonal_trace_cycle b b AuBv AvBu hu hv).2.2.symm
  let u : TraceFactorization (U * V) t :=
    { H := H, G := H, ι := ℕ, κ := ℕ, b := b, c := b, P := Bu, A := AuBv, C := Av, summable_A := hu,
      summable_C := hAv, trace_eq := rfl,
      eq_comp := by rw [← hUeq, ← hVeq]; rfl }
  let v : TraceFactorization (V * U) t :=
    { H := H, G := H, ι := ℕ, κ := ℕ, b := b, c := b, P := Bv, A := AvBu, C := Au, summable_A := hv,
      summable_C := hAu, trace_eq := ht,
      eq_comp := by rw [← hUeq, ← hVeq]; rfl }
  simpa only [sub_eq_add_neg, add_neg_cancel] using (show Nonempty _ from ⟨u.add v.neg⟩)

private theorem traceFactorization_sum [CompleteSpace X] {ι : Type} (s : Finset ι)
    (T : ι → Operators 𝕜 X) (h : ∀ i ∈ s, Nonempty (TraceFactorization (T i) 0)) :
    Nonempty (TraceFactorization (∑ i ∈ s, T i) 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : IsNuclear (0 : Operators 𝕜 X) := ⟨0, 0, by simp [Represents]⟩
    simpa using traceFactorization_commutator 0 0 h0 h0
  | insert i s hi ih =>
    obtain ⟨a⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨b⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi, add_zero] using (show Nonempty _ from ⟨a.add b⟩)

private theorem commutator_eq_remove_scalar (U V : Operators 𝕜 X) (a b : 𝕜) :
    (U - a • ContinuousLinearMap.id 𝕜 X) * (V - b • ContinuousLinearMap.id 𝕜 X) -
      (V - b • ContinuousLinearMap.id 𝕜 X) * (U - a • ContinuousLinearMap.id 𝕜 X) = U * V - V * U := by
  change (U - a • (1 : Operators 𝕜 X)) * (V - b • 1) -
    (V - b • 1) * (U - a • 1) = _
  simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul,
    mul_comm b a]
  abel

theorem finiteRank_trace_zero_of_sumOfCommutators [CompleteSpace X] (hX : SectionNineHypotheses 𝕜 X)
    {T : Operators 𝕜 X} (hT : IsFiniteRank T) (h : IsSumOfCommutators T) : FiniteRankTrace T hT = 0 := by
  obtain ⟨n, A, B, hTsum⟩ := h
  have hpair (i : Fin n) (_ : i ∈ Finset.univ) :
      Nonempty (TraceFactorization (A i * B i - B i * A i) 0) := by
    obtain ⟨a, ha⟩ := hX.2 (A i)
    obtain ⟨b, hb⟩ := hX.2 (B i)
    rw [← commutator_eq_remove_scalar (A i) (B i) a b]
    exact traceFactorization_commutator _ _ ha hb
  obtain ⟨d⟩ : Nonempty (TraceFactorization T 0) := hTsum.symm ▸ traceFactorization_sum _ _ hpair
  exact d.finiteRankTrace_eq hT

private theorem proposition95' (𝕜 : Type) [RCLike 𝕜] : ScalarPlusNuclear.Proposition95 𝕜 := by
  intro X _ _ _ hX
  refine ⟨fun T hT => ⟨finiteRank_trace_zero_of_sumOfCommutators hX hT,
    finiteRank_sumOfCommutators_of_trace_zero hT⟩, fun P hP => ?_⟩
  exact rankOneProjection_not_sumOfCommutators_of_trace_necessity
    (fun _ hT => finiteRank_trace_zero_of_sumOfCommutators hX hT) hP

theorem proposition95Real : ScalarPlusNuclear.Proposition95 ℝ := proposition95' ℝ

theorem proposition95Complex : ScalarPlusNuclear.Proposition95 ℂ := proposition95' ℂ

end ScalarPlusNuclear.Proofs
