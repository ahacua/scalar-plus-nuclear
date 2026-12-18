import ScalarPlusNuclear.Proofs.FiniteChartPath

noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- A sequence of finite chart histories, each formed by extending the preceding one. -/
structure ChartSequence where
  history : ∀ t, FiniteChartHistory t
  next : ℕ → Space ℝ
  nextFinite : ∀ t, FiniteDimensional ℝ (next t).carrier
  inclusion : ∀ t, ((history t).model (Fin.last t)).carrier →ₗᵢ[ℝ] (next t).carrier
  extend_eq : ∀ t, history (t + 1) = (history t).append (next t) (nextFinite t) (inclusion t)

namespace ChartSequence

open FiniteChartHistory

variable (s : ChartSequence)

def model (j : ℕ) : Space ℝ := (s.history j).model (Fin.last j)

theorem finite (j : ℕ) : FiniteDimensional ℝ (s.model j).carrier :=
  (s.history j).finite (Fin.last j)

theorem model_succ_eq_next (j : ℕ) : s.model (j + 1) = s.next j := by
  unfold model
  rw [s.extend_eq j]
  exact (s.history j).append_model_last _ _ _

private theorem history_model_succ {j t : ℕ} (h : j ≤ t) :
    (s.history (t + 1)).model ⟨j, Nat.lt_succ_of_le (h.trans (Nat.le_succ t))⟩ =
      (s.history t).model ⟨j, Nat.lt_succ_of_le h⟩ := by
  rw [s.extend_eq t]
  exact (s.history t).append_model_earlier _ _ _ ⟨j, Nat.lt_succ_of_le h⟩

theorem history_model_eq {j t : ℕ} (h : j ≤ t) :
    (s.history t).model ⟨j, Nat.lt_succ_of_le h⟩ = s.model j := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t h ih => exact (s.history_model_succ h).trans ih

def adj (j : ℕ) : (s.model j).carrier →ₗᵢ[ℝ] (s.model (j + 1)).carrier :=
  chartIsometryCast rfl (s.model_succ_eq_next j).symm (s.inclusion j)

theorem adj_heq_inclusion (j : ℕ) : HEq (s.adj j) (s.inclusion j) :=
  chartIsometryCast_heq _ _ _

private theorem history_adjacent_last (j : ℕ) :
    HEq ((s.history (j + 1)).adjacent (Fin.last j)) (s.inclusion j) := by
  rw [s.extend_eq j]
  exact (s.history j).append_adjacent_last _ _ _

private theorem history_adjacent_succ {j t : ℕ} (h : j < t) :
    HEq ((s.history (t + 1)).adjacent ⟨j, h.trans (Nat.lt_succ_self t)⟩)
      ((s.history t).adjacent ⟨j, h⟩) := by
  rw [s.extend_eq t]
  exact (s.history t).append_adjacent_earlier _ _ _ ⟨j, h⟩

theorem history_adjacent_heq {j t : ℕ} (h : j < t) :
    HEq ((s.history t).adjacent ⟨j, h⟩) (s.adj j) := by
  change j + 1 ≤ t at h
  induction t, h using Nat.le_induction with
  | base => exact (s.history_adjacent_last j).trans (s.adj_heq_inclusion j).symm
  | succ t h ih => exact (s.history_adjacent_succ (Nat.lt_of_succ_le h)).trans ih

def path {i j : ℕ} (h : i ≤ j) : (s.model i).carrier →ₗᵢ[ℝ] (s.model j).carrier :=
  sequentialIsometry s.model s.adj h

instance path_directed :
    DirectedSystem (fun i => (s.model i).carrier) (fun i j h => s.path (i := i) (j := j) h) :=
  sequentialIsometry_directed s.model s.adj

@[simp] theorem path_self (j : ℕ) : s.path (le_rfl : j ≤ j) = LinearIsometry.id :=
  sequentialIsometry_self _ _ _

theorem path_succ {i j : ℕ} (h : i ≤ j) :
    s.path (h.trans (Nat.le_succ j)) = (s.adj j).comp (s.path h) :=
  sequentialIsometry_succ _ _ h

@[simp] theorem path_adjacent (j : ℕ) : s.path (Nat.le_succ j) = s.adj j :=
  sequentialIsometry_adjacent _ _ j

theorem history_path_heq {i j t : ℕ} (h : i ≤ j) (hj : j ≤ t) :
    HEq ((s.history t).boundedPath h hj) (s.path h) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [boundedPath_self, path_self]
    exact chartIsometryId_heq (s.history_model_eq hj)
  | succ j h ih =>
    have hj' : j < t := Nat.lt_of_succ_le hj
    rw [boundedPath_succ _ h hj', s.path_succ h]
    exact chartIsometryComp_heq (s.history_model_eq (h.trans hj'.le))
      (s.history_model_eq hj'.le) (s.history_model_eq hj)
      (s.history_adjacent_heq hj') (ih hj'.le)

end ChartSequence

end ScalarPlusNuclear.Proofs
