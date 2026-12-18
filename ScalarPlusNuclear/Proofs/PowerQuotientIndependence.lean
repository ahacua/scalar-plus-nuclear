import ScalarPlusNuclear.Proofs.CompactPowers
import Mathlib.Data.Set.Finite.Lattice

noncomputable section

open Set Cardinal

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem exists_exclusive_index_after {I : Type} (A : I → Set ℕ)
    (hInf : ∀ α, (A α).Infinite) (hInt : ∀ α β, α ≠ β → (A α ∩ A β).Finite)
    (s : Finset I) (α : I) (N : ℕ) :
    ∃ j : ℕ, N ≤ j ∧ j ∈ A α ∧ ∀ β ∈ s, β ≠ α → j ∉ A β := by
  classical
  let bad := ⋃ β ∈ ((s.erase α : Finset I) : Set I), A α ∩ A β
  have hBad : bad.Finite := (s.erase α).finite_toSet.biUnion fun β hβ =>
    hInt α β (Finset.ne_of_mem_erase hβ).symm
  have hNew := (hInf α).sdiff hBad
  obtain ⟨j, hj, hN⟩ := hNew.exists_gt N
  refine ⟨j, hN.le, hj.1, fun β hβ hβα hjβ => ?_⟩
  exact hj.2 (mem_iUnion₂.mpr ⟨β, Finset.mem_erase.mpr ⟨hβα, hβ⟩, hj.1, hjβ⟩)

theorem pow_mem_compactPower (T : Operators 𝕜 X) (hT : IsCompactOperator T) (r : ℕ) :
    T ^ r ∈ CompactPower 𝕜 X r := by
  apply Submodule.subset_span
  refine ⟨List.replicate r T, List.length_replicate, ?_, List.prod_replicate r T⟩
  intro A hA
  rw [List.eq_of_mem_replicate hA]
  exact hT

/-- The quotient contains an independent family indexed by any almost-disjoint diagonal family
whose individual eigenblocks outrun the spectral bound for the next power. -/
theorem powerQuotient_cardinal_of_diagonal_family {I : Type} {r : ℕ} (p : ℝ)
    (A : I → Set ℕ) (hInf : ∀ α, (A α).Infinite) (hInt : ∀ α β, α ≠ β → (A α ∩ A β).Finite)
    (E : ℕ → Submodule 𝕜 X) (hFin : ∀ j, FiniteDimensional 𝕜 (E j))
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    (v : I → Operators 𝕜 X) (hv : ∀ α, IsCompactOperator (v α))
    (heigIn : ∀ α j, j ∈ A α → ∀ x ∈ E j, (v α ^ r) x = ((t j : 𝕜) ^ r) • x)
    (heigOut : ∀ α j, j ∉ A α → ∀ x ∈ E j, (v α ^ r) x = 0)
    (hGrow : ∀ (a : ℝ), 0 < a → ∀ B : ℝ, ∃ N : ℕ, ∀ j ≥ N,
      B < (Module.finrank 𝕜 (E j) : ℝ) * (a * t j ^ r) ^ p)
    (hBound : ∀ T ∈ CompactPower 𝕜 X (r + 1), ∃ B : ℝ,
      ∀ eigenvalue : 𝕜, eigenvalue ≠ 0 → ∀ U : Submodule 𝕜 X, FiniteDimensional 𝕜 U →
        (∀ x ∈ U, T x = eigenvalue • x) → (Module.finrank 𝕜 U : ℝ) * ‖eigenvalue‖ ^ p ≤ B) :
    #I ≤ QuotientDimension (CompactPower 𝕜 X r) (CompactPower 𝕜 X (r + 1)) := by
  classical
  let U := CompactPower 𝕜 X r
  let V := CompactPower 𝕜 X (r + 1)
  let Q := V.comap U.subtype
  let w (α : I) : U := ⟨v α ^ r, pow_mem_compactPower (v α) (hv α) r⟩
  let z (α : I) : U ⧸ Q := Q.mkQ (w α)
  suffices LinearIndependent 𝕜 z by
    simpa only [QuotientDimension, Cardinal.lift_id] using this.cardinal_le_rank
  rw [linearIndependent_iff']
  intro s f hsumZ α hα
  by_contra hαnz
  let T : Operators 𝕜 X := ∑ β ∈ s, f β • v β ^ r
  have hQ : (∑ β ∈ s, f β • w β) ∈ Q := by
    apply (Submodule.Quotient.mk_eq_zero Q).1
    change Q.mkQ (∑ β ∈ s, f β • w β) = 0
    simpa only [map_sum, map_smul, z] using hsumZ
  have hTV : T ∈ V := by
    change (↑(∑ β ∈ s, f β • w β) : Operators 𝕜 X) ∈ V at hQ
    simpa only [Submodule.coe_sum, Submodule.coe_smul, w, T] using hQ
  obtain ⟨B, hB⟩ := hBound T hTV
  obtain ⟨N, hGrow⟩ := hGrow ‖f α‖ (norm_pos_iff.mpr hαnz) B
  obtain ⟨j, hjN, hjα, hjβ⟩ := exists_exclusive_index_after A hInf hInt s α N
  let eigenvalue := f α * ((t j : ℝ) : 𝕜) ^ r
  have hNormEigenvalue : ‖eigenvalue‖ = ‖f α‖ * t j ^ r := by
    change ‖f α * ((t j : ℝ) : 𝕜) ^ r‖ = _
    rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_pos (ht j)]
  have hEigenvalue : eigenvalue ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hNormEigenvalue]
    exact mul_pos (norm_pos_iff.mpr hαnz) (pow_pos (ht j) _)
  have hEig (x : X) (hx : x ∈ E j) : T x = eigenvalue • x := by
    change (∑ β ∈ s, f β • v β ^ r : Operators 𝕜 X) x = _
    rw [sum_apply, Finset.sum_eq_single α]
    · change f α • (v α ^ r) x = _
      rw [heigIn α j hjα x hx, smul_smul]
    · intro β hβ hβα
      change f β • (v β ^ r) x = 0
      rw [heigOut β j (hjβ β hβ hβα) x hx, smul_zero]
    · exact fun h => (h hα).elim
  have hb := hB eigenvalue hEigenvalue (E j) (hFin j) hEig
  rw [hNormEigenvalue] at hb
  exact (not_lt_of_ge hb) (hGrow j hjN)

end ScalarPlusNuclear.Proofs
