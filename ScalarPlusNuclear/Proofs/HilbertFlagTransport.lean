import ScalarPlusNuclear.Consequences
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

noncomputable section

open scoped InnerProductSpace
open Set Submodule InnerProductSpace

namespace ScalarPlusNuclear.Proofs

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def flagSpan {n : ℕ} (u : Fin n → H) (s : Set (Fin n)) : Submodule ℂ H :=
  Submodule.span ℂ (u '' s)

theorem flagSpan_map {n : ℕ} (u : Fin n → H) (s : Set (Fin n)) (A : Operators ℂ H) :
    (flagSpan u s).map A.toLinearMap = flagSpan (fun i => A (u i)) s := by
  rw [flagSpan, Submodule.map_span, Set.image_image]
  rfl

private theorem orthogonal_to_priorFlag {n : ℕ} {u : Fin n → H} (hu : Orthonormal ℂ u)
    (i : Fin n) {y : H} (hy : y ∈ flagSpan u (Set.Iio i)) : ⟪u i, y⟫_ℂ = 0 := by
  have hle : flagSpan u (Set.Iio i) ≤ (innerSL ℂ (u i)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact hu.2 (ne_of_gt hj)
  exact hle hy

private theorem transported_diagonal_mul {n : ℕ} {u v : Fin n → H}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) (A : Operators ℂ H) (i : Fin n)
    {y : H} (hy : y ∈ flagSpan u (Set.Iic i))
    (hA : ∀ x ∈ flagSpan u (Set.Iio i), A x ∈ flagSpan v (Set.Iio i)) :
    ⟪v i, A y⟫_ℂ = ⟪v i, A (u i)⟫_ℂ * ⟪u i, y⟫_ℂ := by
  have hs : Set.Iic i = insert i (Set.Iio i) := by
    ext j
    simp [le_iff_lt_or_eq, or_comm, eq_comm]
  rw [flagSpan, hs, Set.image_insert_eq, Submodule.span_insert] at hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
  have hrest : ⟪u i, y₂⟫_ℂ = 0 := orthogonal_to_priorFlag hu i hy₂
  have hrestA : ⟪v i, A y₂⟫_ℂ = 0 := orthogonal_to_priorFlag hv i (hA y₂ hy₂)
  simp [map_add, map_smul, inner_add_right, inner_smul_right, hrest, hrestA,
    inner_self_eq_norm_sq_to_K, hu.1, mul_comm]

private theorem gramSchmidt_flagSpan_iic {n : ℕ} (u : Fin n → H) (i : Fin n) :
    flagSpan (gramSchmidtNormed ℂ u) (Set.Iic i) = flagSpan u (Set.Iic i) :=
  (span_gramSchmidtNormed (𝕜 := ℂ) u _).trans (span_gramSchmidt_Iic ℂ u i)

private theorem gramSchmidt_flagSpan_iio {n : ℕ} (u : Fin n → H) (i : Fin n) :
    flagSpan (gramSchmidtNormed ℂ u) (Set.Iio i) = flagSpan u (Set.Iio i) :=
  (span_gramSchmidtNormed (𝕜 := ℂ) u _).trans (span_gramSchmidt_Iio ℂ u i)

/-- Along the transported flags the diagonal of a product is the product of the diagonals. -/
theorem hilbertFlagTransport {n : ℕ} {u v : Fin n → H}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (R : List (Operators ℂ H)) (hR : R ≠ [])
    (hind : LinearIndependent ℂ (fun i => R.prod (u i)))
    (hflag : ∀ i, flagSpan (fun j => R.prod (u j)) (Set.Iio i) = flagSpan v (Set.Iio i)) :
    ∃ (a b : Fin R.length → Fin n → H), (∀ j, Orthonormal ℂ (a j)) ∧ (∀ j, Orthonormal ℂ (b j)) ∧
      ∀ i, ⟪v i, R.prod (u i)⟫_ℂ = ∏ j, ⟪b j i, R.get j (a j i)⟫_ℂ := by
  induction R generalizing v with
  | nil => exact (hR rfl).elim
  | cons A R ih =>
    by_cases hR0 : R = []
    · subst R
      exact ⟨fun _ => u, fun _ => v, fun _ => hu, fun _ => hv, fun i => by simp⟩
    let f (i : Fin n) := R.prod (u i)
    have hfind : LinearIndependent ℂ f := LinearIndependent.of_comp A.toLinearMap hind
    let w := gramSchmidtNormed ℂ f
    have hw : Orthonormal ℂ w := gramSchmidtNormed_orthonormal hfind
    have hwiic (i) : flagSpan w (Set.Iic i) = flagSpan f (Set.Iic i) := gramSchmidt_flagSpan_iic f i
    have hwiio (i) : flagSpan w (Set.Iio i) = flagSpan f (Set.Iio i) := gramSchmidt_flagSpan_iio f i
    obtain ⟨a, b, ha, hb, he⟩ := ih hw hR0 hfind (fun i => (hwiio i).symm)
    let a' : Fin (R.length + 1) → Fin n → H := Fin.cons w a
    let b' : Fin (R.length + 1) → Fin n → H := Fin.cons v b
    refine ⟨a', b', ?_, ?_, ?_⟩
    · intro j
      exact Fin.cases hw ha j
    · intro j
      exact Fin.cases hv hb j
    · intro i
      have hpre (x : H) (hx : x ∈ flagSpan w (Set.Iio i)) : A x ∈ flagSpan v (Set.Iio i) := by
        have hMap : (flagSpan w (Set.Iio i)).map A.toLinearMap = flagSpan v (Set.Iio i) := by
          rw [hwiio, flagSpan_map]
          exact hflag i
        exact hMap ▸ Submodule.mem_map_of_mem hx
      have hpoint : f i ∈ flagSpan w (Set.Iic i) := by
        rw [hwiic]
        exact Submodule.subset_span ⟨i, Set.mem_Iic.mpr le_rfl, rfl⟩
      change ⟪v i, A (f i)⟫_ℂ = ∏ j : Fin (R.length + 1),
        ⟪b' j i, (A :: R).get j (a' j i)⟫_ℂ
      rw [Fin.prod_univ_succ]
      change ⟪v i, A (f i)⟫_ℂ = ⟪v i, A (w i)⟫_ℂ *
        (∏ j : Fin R.length, ⟪b j i, R.get j (a j i)⟫_ℂ)
      rw [← he i]
      exact transported_diagonal_mul hw hv A i hpoint hpre

end ScalarPlusNuclear.Proofs
