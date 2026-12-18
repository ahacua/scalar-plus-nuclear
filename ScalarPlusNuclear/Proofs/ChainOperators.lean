import ScalarPlusNuclear.Construction
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A uniformly bounded sequence of compatible restrictions determines a map on the completion. -/
theorem extend_operator_along_chain (U : ℕ → Submodule ℝ X) (hU : Monotone U)
    (hdense : Dense (↑(⨆ n, U n) : Set X)) (B : ℝ)
    (f : U 0 →L[ℝ] Y) (hf : ‖f‖ ≤ B)
    (step : ∀ (n : ℕ) (A : U n →L[ℝ] Y), ‖A‖ ≤ B →
      ∃ A' : U (n + 1) →L[ℝ] Y, ‖A'‖ ≤ B ∧
        ∀ x, A' (Submodule.inclusion (hU (Nat.le_succ n)) x) = A x) :
    ∃ F : X →L[ℝ] Y, ‖F‖ ≤ B ∧ ∀ x : U 0, F x.val = f x := by
  classical
  have hB := (norm_nonneg f).trans hf
  let A : (n : ℕ) → {A : U n →L[ℝ] Y // ‖A‖ ≤ B} :=
    Nat.rec ⟨f, hf⟩ fun n x => ⟨(step n x.val x.property).choose,
      (step n x.val x.property).choose_spec.1⟩
  have hA (n : ℕ) (x : U n) :
      (A (n + 1)).val (Submodule.inclusion (hU (Nat.le_succ n)) x) = (A n).val x :=
    (step n (A n).val (A n).property).choose_spec.2 x
  have heq {n m : ℕ} (hm : n ≤ m) (x : U n) :
      (A m).val (Submodule.inclusion (hU hm) x) = (A n).val x := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact (hA m (Submodule.inclusion (hU hm) x)).trans ih
  let V := ⨆ n, U n
  have hex (x : V) : ∃ n, x.val ∈ U n :=
    (Submodule.mem_iSup_of_directed U hU.directed_le).mp x.property
  let value (x : V) := (A (hex x).choose).val ⟨x.val, (hex x).choose_spec⟩
  have value_eq (x : V) (n : ℕ) (hx : x.val ∈ U n) : value x = (A n).val ⟨x.val, hx⟩ := by
    exact (heq (le_max_left (hex x).choose n) ⟨x.val, (hex x).choose_spec⟩).symm.trans
      (heq (le_max_right (hex x).choose n) ⟨x.val, hx⟩)
  let L : V →ₗ[ℝ] Y := {
    toFun := value
    map_add' x y := by
      obtain ⟨i, hi⟩ := hex x
      obtain ⟨j, hj⟩ := hex y
      have hx := hU (le_max_left i j) hi
      have hy := hU (le_max_right i j) hj
      rw [value_eq (x + y) (max i j) ((U _).add_mem hx hy),
        value_eq x (max i j) hx, value_eq y (max i j) hy]
      exact map_add (A (max i j)).val ⟨x.val, hx⟩ ⟨y.val, hy⟩
    map_smul' a x := by
      obtain ⟨i, hi⟩ := hex x
      rw [value_eq (a • x) i ((U i).smul_mem a hi), value_eq x i hi]
      exact map_smul (A i).val a ⟨x.val, hi⟩ }
  have hL (x : V) : ‖L x‖ ≤ B * ‖V.subtype x‖ :=
    (A (hex x).choose).val.le_of_opNorm_le (A (hex x).choose).property
      ⟨x.val, (hex x).choose_spec⟩
  have hd : DenseRange V.subtype := by
    apply hdense.mono
    intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩
  let F := L.extendOfNorm V.subtype
  refine ⟨F, LinearMap.opNorm_extendOfNorm_le hd hB hL, ?_⟩
  intro x
  let x' : V := ⟨x.val, le_iSup U 0 x.property⟩
  exact (LinearMap.extendOfNorm_eq (f := L) hd ⟨B, hL⟩ x').trans (value_eq x' 0 x.property)

end ScalarPlusNuclear.Proofs
