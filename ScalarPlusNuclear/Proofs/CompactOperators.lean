import ScalarPlusNuclear.Consequences
import ScalarPlusNuclear.Proofs.Nuclear

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The operator-norm closed subspace of compact endomorphisms. -/
abbrev compactEndomorphisms (𝕜 X : Type) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] := compactOperator (RingHom.id 𝕜) X X

instance compactEndomorphisms_complete [CompleteSpace X] : CompleteSpace (compactEndomorphisms 𝕜 X) :=
  isClosed_setOfPred_isCompactOperator.completeSpace_coe

theorem compact_smul_one_eq_zero (hX : ¬ FiniteDimensional 𝕜 X) {a : 𝕜}
    (h : IsCompactOperator ⇑(a • (1 : Operators 𝕜 X))) : a = 0 := by
  by_contra hne
  have h' : IsCompactOperator ⇑(a⁻¹ • (a • (1 : Operators 𝕜 X))) := h.smul a⁻¹
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h'
  exact hX ((isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜)).1 h')

theorem compact_sub_scalar_unique (hX : ¬ FiniteDimensional 𝕜 X)
    {T : Operators 𝕜 X} {a b : 𝕜}
    (ha : IsCompactOperator ⇑(T - a • 1)) (hb : IsCompactOperator ⇑(T - b • 1)) : a = b := by
  have heq : (T - b • 1) - (T - a • 1) = (a - b) • (1 : Operators 𝕜 X) := by
    rw [sub_smul]
    abel
  have h : IsCompactOperator ⇑((T - b • 1) - (T - a • 1)) := hb.sub ha
  rw [heq] at h
  exact sub_eq_zero.mp (compact_smul_one_eq_zero hX h)

variable [CompleteSpace X]

theorem exists_compact_sub_scalar (hX : SectionNineHypotheses 𝕜 X) (T : Operators 𝕜 X) :
    ∃ a : 𝕜, IsCompactOperator ⇑(T - a • 1) := by
  obtain ⟨a, ha⟩ := hX.2 T
  exact ⟨a, isNuclear_isCompactOperator ha⟩

theorem isCompactOperator_isNuclear (hX : SectionNineHypotheses 𝕜 X)
    {T : Operators 𝕜 X} (hT : IsCompactOperator T) : IsNuclear T := by
  obtain ⟨a, ha⟩ := hX.2 T
  have hzero : IsCompactOperator ⇑(T - (0 : 𝕜) • (1 : Operators 𝕜 X)) := by simpa using hT
  have h : a = 0 := compact_sub_scalar_unique hX.1 (isNuclear_isCompactOperator ha) hzero
  simpa [h] using ha

theorem compact_approximable_nuclear (hX : SectionNineHypotheses 𝕜 X) (T : Operators 𝕜 X) :
    (IsApproximable T ↔ IsCompactOperator T) ∧ (IsCompactOperator T ↔ IsNuclear T) :=
  ⟨⟨isApproximable_isCompactOperator, fun h => isNuclear_isApproximable
    (isCompactOperator_isNuclear hX h)⟩, ⟨isCompactOperator_isNuclear hX, isNuclear_isCompactOperator⟩⟩

/-- The unique scalar from the decomposition modulo the compact operators. -/
def compactScalar (hX : SectionNineHypotheses 𝕜 X) (T : Operators 𝕜 X) : 𝕜 :=
  Classical.choose (exists_compact_sub_scalar hX T)

theorem compact_sub_compactScalar (hX : SectionNineHypotheses 𝕜 X) (T : Operators 𝕜 X) :
    IsCompactOperator ⇑(T - compactScalar hX T • 1) :=
  Classical.choose_spec (exists_compact_sub_scalar hX T)

theorem compact_sub_scalar_iff (hX : SectionNineHypotheses 𝕜 X) (T : Operators 𝕜 X) (a : 𝕜) :
    IsCompactOperator ⇑(T - a • 1) ↔ a = compactScalar hX T :=
  ⟨fun h => compact_sub_scalar_unique hX.1 h (compact_sub_compactScalar hX T),
    fun h => h ▸ compact_sub_compactScalar hX T⟩

/-- Scalar extraction is a unital character since compact endomorphisms form a two-sided ideal. -/
def scalarCharacter (hX : SectionNineHypotheses 𝕜 X) : Operators 𝕜 X →ₐ[𝕜] 𝕜 where
  toFun := compactScalar hX
  map_zero' := by
    symm
    apply (compact_sub_scalar_iff hX _ _).1
    simpa using (isCompactOperator_zero : IsCompactOperator (0 : X → X))
  map_one' := by
    symm
    apply (compact_sub_scalar_iff hX _ _).1
    simpa using (isCompactOperator_zero : IsCompactOperator (0 : X → X))
  map_add' T U := by
    symm
    apply (compact_sub_scalar_iff hX _ _).1
    have ha := compact_sub_compactScalar hX T
    have hb := compact_sub_compactScalar hX U
    rw [add_smul, show T + U - (compactScalar hX T • 1 + compactScalar hX U • 1) =
      (T - compactScalar hX T • 1) + (U - compactScalar hX U • 1) by abel]
    exact ha.add hb
  map_mul' T U := by
    symm
    apply (compact_sub_scalar_iff hX _ _).1
    let a := compactScalar hX T
    let b := compactScalar hX U
    have h₁ : IsCompactOperator ⇑((T - a • 1) * U) := (compact_sub_compactScalar hX T).comp_clm U
    have h₂ : IsCompactOperator ⇑(a • (U - b • 1)) := (compact_sub_compactScalar hX U).smul a
    have h : IsCompactOperator ⇑(((T - a • 1) * U) + a • (U - b • 1)) := h₁.add h₂
    have heq : ((T - a • 1) * U) + a • (U - b • 1) = T * U - (a * b) • 1 := by
      rw [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul]
      abel
    simpa only [heq, a, b] using h
  commutes' a := by
    symm
    apply (compact_sub_scalar_iff hX _ _).1
    change IsCompactOperator ⇑(algebraMap 𝕜 (Operators 𝕜 X) a - a • 1)
    rw [Algebra.algebraMap_eq_smul_one, sub_self]
    exact isCompactOperator_zero

theorem scalarCharacter_spec (hX : SectionNineHypotheses 𝕜 X) : IsScalarCharacter (scalarCharacter hX) :=
  fun T a => (compact_approximable_nuclear hX (T - a • 1)).2.symm.trans
    (compact_sub_scalar_iff hX T a)

end ScalarPlusNuclear.Proofs
