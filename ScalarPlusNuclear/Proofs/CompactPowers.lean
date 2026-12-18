import ScalarPlusNuclear.Proofs.CompactIdeal

noncomputable section

open Set Topology

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem compactPower_subset_compact {r : ℕ} (hr : 0 < r) :
    CompactPower 𝕜 X r ≤ compactEndomorphisms 𝕜 X := by
  apply Submodule.span_le.mpr
  rintro T ⟨L, hlen, hall, hprod⟩
  subst T
  cases L with
  | nil => simp at hlen; omega
  | cons A rest =>
    have hA := hall A (List.mem_cons_self ..)
    exact hA.comp_clm rest.prod

theorem compactPower_succ_le {r : ℕ} (hr : 0 < r) :
    CompactPower 𝕜 X (r + 1) ≤ CompactPower 𝕜 X r := by
  apply Submodule.span_le.mpr
  rintro T ⟨L, hlen, hall, hprod⟩
  cases L with
  | nil => simp at hlen
  | cons A rest =>
    cases rest with
    | nil => simp at hlen; omega
    | cons B tail =>
      apply Submodule.subset_span
      refine ⟨(A * B) :: tail, ?_, ?_, ?_⟩
      · simpa only [List.length_cons] using (show tail.length + 1 = r by
          simp only [List.length_cons] at hlen
          omega)
      · intro C hC
        rcases List.mem_cons.mp hC with rfl | hTail
        · have hA := hall A (List.mem_cons_self ..)
          exact hA.comp_clm B
        · exact hall C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hTail))
      · simpa only [List.prod_cons, mul_assoc] using hprod

theorem rankOne_mem_compactPower {r : ℕ} (hr : 0 < r) (f : Dual 𝕜 X) (y : X) :
    f.smulRight y ∈ CompactPower 𝕜 X r := by
  by_cases hf : f = 0
  · simp [hf]
  have hx : ∃ x : X, f x ≠ 0 := by
    by_contra! h
    exact hf (ContinuousLinearMap.ext h)
  obtain ⟨x, hx⟩ := hx
  let u := (f x)⁻¹ • x
  have hu : f u = 1 := by simp [u, hx]
  let R := f.smulRight y
  let Q := f.smulRight u
  have hRQ : R * Q = R := by
    ext z
    change f (f z • u) • y = f z • y
    rw [map_smul, hu, smul_eq_mul, mul_one]
  have hpow (k : ℕ) : R * Q ^ k = R := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, hRQ]
  apply Submodule.subset_span
  refine ⟨R :: List.replicate (r - 1) Q, ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_replicate]
    omega
  · intro T hT
    rcases List.mem_cons.mp hT with rfl | hT
    · exact isFiniteRank_isCompactOperator (isFiniteRank_rankOne f y)
    · have h : T = Q := List.eq_of_mem_replicate hT
      simpa only [h] using isFiniteRank_isCompactOperator (isFiniteRank_rankOne f u)
  · simpa only [List.prod_cons, List.prod_replicate] using hpow (r - 1)

theorem isFiniteRank_mem_compactPower {r : ℕ} (hr : 0 < r) {T : Operators 𝕜 X}
    (hT : IsFiniteRank T) : T ∈ CompactPower 𝕜 X r := by
  obtain ⟨n, f, y, heq⟩ := isFiniteRank_exists_sum_smulRight hT
  rw [heq]
  exact (CompactPower 𝕜 X r).sum_mem fun i _ => rankOne_mem_compactPower hr (f i) (y i)

theorem closure_compactPower [CompleteSpace X] (hX : SectionNineHypotheses 𝕜 X)
    {r : ℕ} (hr : 0 < r) :
    closure (CompactPower 𝕜 X r : Set (Operators 𝕜 X)) = {T : Operators 𝕜 X | IsCompactOperator T} := by
  apply le_antisymm
  · exact closure_minimal (compactPower_subset_compact hr) isClosed_setOfPred_isCompactOperator
  · intro T hT
    have h := (compact_approximable_nuclear hX T).1.2 hT
    exact closure_mono (fun _ hS => isFiniteRank_mem_compactPower hr hS) h

theorem continuous_pointDerivation_eq_zero [CompleteSpace X] (hX : SectionNineHypotheses 𝕜 X)
    {D : Operators 𝕜 X →ₗ[𝕜] 𝕜} (hD : IsPointDerivation (scalarCharacter hX) D)
    (hc : Continuous D) : D = 0 := by
  let χ := scalarCharacter hX
  have hOne : D 1 = 0 := by
    have h := hD 1 1
    simp only [mul_one, map_one, one_mul] at h
    linear_combination -h
  have hK (T : Operators 𝕜 X) (hT : IsCompactOperator T) : χ T = 0 := by
    symm
    exact (compact_sub_scalar_iff hX T 0).1 (by simpa using hT)
  have hPower : CompactPower 𝕜 X 2 ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro T ⟨L, hlen, hall, hprod⟩
    obtain ⟨A, B, rfl⟩ : ∃ A B, L = [A, B] := by
      match L with
      | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
      | [A, B] => exact ⟨A, B, rfl⟩
    rw [← hprod, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    change D (A * B) = 0
    rw [hD, hK A (hall A (by simp)), hK B (hall B (by simp)), zero_mul, mul_zero, add_zero]
  have hDcompact (T : Operators 𝕜 X) (hT : IsCompactOperator T) : D T = 0 := by
    apply LinearMap.mem_ker.mp
    apply closure_minimal hPower (isClosed_singleton.preimage hc)
    rwa [closure_compactPower hX (r := 2) (by decide)]
  ext T
  change D T = 0
  have h := hDcompact (T - χ T • 1) (compact_sub_compactScalar hX T)
  simpa only [map_sub, map_smul, hOne, smul_zero, sub_zero] using h

end ScalarPlusNuclear.Proofs
