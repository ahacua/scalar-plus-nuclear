import ScalarPlusNuclear.Proofs.DisjointProjectionStep

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private structure ProjectionStep (P : TraceProjection 𝕜 X) (d : ℕ) where
  block : TraceProjection 𝕜 X
  dimension : Module.finrank 𝕜 block.proj.range = d
  left_zero : P.proj * block.proj = 0
  right_zero : block.proj * P.proj = 0
  norm_bound : ‖block.proj‖ ≤ 12 * Real.sqrt d

private def ProjectionStep.next {P : TraceProjection 𝕜 X} {d : ℕ} (S : ProjectionStep P d) :
    TraceProjection 𝕜 X :=
  ⟨P.proj + S.block.proj, isFiniteRank_add P.finiteRank S.block.finiteRank, by
    rw [add_mul, mul_add, mul_add, P.idempotent, S.left_zero, S.right_zero,
      S.block.idempotent, add_zero, zero_add]⟩

private theorem ProjectionStep.left_parent {P : TraceProjection 𝕜 X} {d : ℕ} (S : ProjectionStep P d) :
    P.proj * S.next.proj = P.proj := by
  change P.proj * (P.proj + S.block.proj) = _
  rw [mul_add, P.idempotent, S.left_zero, add_zero]

private theorem ProjectionStep.right_parent {P : TraceProjection 𝕜 X} {d : ℕ} (S : ProjectionStep P d) :
    S.next.proj * P.proj = P.proj := by
  change (P.proj + S.block.proj) * P.proj = _
  rw [add_mul, P.idempotent, S.right_zero, add_zero]

private theorem ProjectionStep.left_block {P : TraceProjection 𝕜 X} {d : ℕ} (S : ProjectionStep P d) :
    S.block.proj * S.next.proj = S.block.proj := by
  change S.block.proj * (P.proj + S.block.proj) = _
  rw [mul_add, S.right_zero, S.block.idempotent, zero_add]

private theorem ProjectionStep.right_block {P : TraceProjection 𝕜 X} {d : ℕ} (S : ProjectionStep P d) :
    S.next.proj * S.block.proj = S.block.proj := by
  change (P.proj + S.block.proj) * S.block.proj = _
  rw [add_mul, S.left_zero, S.block.idempotent, zero_add]

private def projectionStep (hX : ¬ FiniteDimensional 𝕜 X) (P : TraceProjection 𝕜 X)
    {d : ℕ} (hd : 0 < d) : ProjectionStep P d := by
  apply Classical.choice
  obtain ⟨Q, hdim, hleft, hright, hn⟩ := exists_disjoint_projection_step hX P hd
  exact ⟨⟨Q, hdim, hleft, hright, hn⟩⟩

private def projectionChain (hX : ¬ FiniteDimensional 𝕜 X) (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) :
    ℕ → TraceProjection 𝕜 X
  | 0 => TraceProjection.zero
  | n + 1 => (projectionStep hX (projectionChain hX d hd n) (hd n)).next

theorem exists_disjoint_projections (hX : ¬ FiniteDimensional 𝕜 X) (d : ℕ → ℕ)
    (hd : ∀ n, 0 < d n) : ∃ P : ℕ → Operators 𝕜 X,
    (∀ n, P n * P n = P n) ∧ (∀ n, IsFiniteRank (P n)) ∧
      (∀ n, Module.finrank 𝕜 (LinearMap.range (P n).toLinearMap) = d n) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ (∀ n, ‖P n‖ ≤ 12 * Real.sqrt (d n)) := by
  let C := projectionChain hX d hd
  let S (n : ℕ) := projectionStep hX (C n) (hd n)
  let P (n : ℕ) := (S n).block.proj
  have hChain {i j : ℕ} (hij : i ≤ j) :
      (C i).proj * (C j).proj = (C i).proj ∧ (C j).proj * (C i).proj = (C i).proj := by
    induction j with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      exact ⟨(C 0).idempotent, (C 0).idempotent⟩
    | succ j ih =>
      by_cases hi : i = j + 1
      · rw [hi]
        exact ⟨(C (j + 1)).idempotent, (C (j + 1)).idempotent⟩
      have h := ih (by omega)
      have hl : (C j).proj * (C (j + 1)).proj = (C j).proj := (S j).left_parent
      have hr : (C (j + 1)).proj * (C j).proj = (C j).proj := (S j).right_parent
      constructor
      · calc
          _ = ((C i).proj * (C j).proj) * (C (j + 1)).proj := by rw [h.1]
          _ = _ := by rw [mul_assoc, hl, h.1]
      · calc
          _ = (C (j + 1)).proj * ((C j).proj * (C i).proj) := by rw [h.2]
          _ = _ := by rw [← mul_assoc, hr, h.2]
  have horth {i j : ℕ} (hij : i < j) : P i * P j = 0 ∧ P j * P i = 0 := by
    have hl : P i * (C (i + 1)).proj = P i := (S i).left_block
    have hr : (C (i + 1)).proj * P i = P i := (S i).right_block
    have h := hChain hij
    have hpj : (C j).proj * P j = 0 := (S j).left_zero
    have hjp : P j * (C j).proj = 0 := (S j).right_zero
    constructor
    · calc
        _ = (P i * (C (i + 1)).proj) * P j := by rw [hl]
        _ = (P i * ((C (i + 1)).proj * (C j).proj)) * P j := by rw [h.1]
        _ = _ := by rw [mul_assoc, mul_assoc, hpj, mul_zero, mul_zero]
    · calc
        _ = P j * ((C (i + 1)).proj * P i) := by rw [hr]
        _ = P j * (((C j).proj * (C (i + 1)).proj) * P i) := by rw [h.2]
        _ = _ := by rw [← mul_assoc, ← mul_assoc, hjp, zero_mul, zero_mul]
  refine ⟨P, fun n => (S n).block.idempotent, fun n => (S n).block.finiteRank,
    fun n => (S n).dimension, ?_, fun n => (S n).norm_bound⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact (horth hij).1
  · exact (horth hji).2

end ScalarPlusNuclear.Proofs
