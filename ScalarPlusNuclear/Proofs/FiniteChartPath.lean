import ScalarPlusNuclear.Proofs.FiniteChartHistory

noncomputable section

namespace ScalarPlusNuclear.Proofs

namespace FiniteChartHistory

variable {n : ℕ} (a : FiniteChartHistory n)

/-- Extend a finite history by repeating its final chart indefinitely. -/
def paddedModel (j : ℕ) : Space ℝ :=
  a.model ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem paddedModel_of_le {j : ℕ} (hj : j ≤ n) :
    a.paddedModel j = a.model ⟨j, Nat.lt_succ_of_le hj⟩ :=
  congrArg a.model (Fin.ext (min_eq_left hj))

theorem paddedModel_of_ge {j : ℕ} (hj : n ≤ j) :
    a.paddedModel j = a.model (Fin.last n) :=
  congrArg a.model (Fin.ext (min_eq_right hj))

def paddedAdjacent (j : ℕ) : (a.paddedModel j).carrier →ₗᵢ[ℝ]
    (a.paddedModel (j + 1)).carrier :=
  if hj : j < n then
    chartIsometryCast (a.paddedModel_of_le hj.le).symm
      (a.paddedModel_of_le (Nat.succ_le_of_lt hj)).symm (a.adjacent ⟨j, hj⟩)
  else
    chartIsometryCast (a.paddedModel_of_ge (Nat.le_of_not_gt hj)).symm
      (a.paddedModel_of_ge (by omega)).symm LinearIsometry.id

theorem paddedAdjacent_of_lt {j : ℕ} (hj : j < n) :
    HEq (a.paddedAdjacent j) (a.adjacent ⟨j, hj⟩) := by
  rw [paddedAdjacent, dite_eq_left hj]
  exact chartIsometryCast_heq _ _ _

def paddedPath {i j : ℕ} (h : i ≤ j) :
    (a.paddedModel i).carrier →ₗᵢ[ℝ] (a.paddedModel j).carrier :=
  sequentialIsometry a.paddedModel a.paddedAdjacent h

@[simp]
theorem paddedPath_self (j : ℕ) :
    a.paddedPath (le_rfl : j ≤ j) = LinearIsometry.id :=
  sequentialIsometry_self _ _ _

theorem paddedPath_succ {i j : ℕ} (h : i ≤ j) :
    a.paddedPath (h.trans (Nat.le_succ j)) = (a.paddedAdjacent j).comp (a.paddedPath h) :=
  sequentialIsometry_succ _ _ h

theorem paddedPath_adjacent_of_lt {j : ℕ} (hj : j < n) :
    HEq (a.paddedPath (Nat.le_succ j)) (a.adjacent ⟨j, hj⟩) := by
  change HEq (sequentialIsometry a.paddedModel a.paddedAdjacent (Nat.le_succ j)) _
  rw [sequentialIsometry_adjacent]
  exact a.paddedAdjacent_of_lt hj

/-- The path between original charts, with both endpoints bounded by the history. -/
def boundedPath {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) :
    (a.model ⟨i, Nat.lt_succ_of_le (h.trans hj)⟩).carrier →ₗᵢ[ℝ]
      (a.model ⟨j, Nat.lt_succ_of_le hj⟩).carrier :=
  Nat.leRecOn (C := fun k => ∀ hk : k ≤ n,
    (a.model ⟨i, Nat.lt_succ_of_le (h.trans hj)⟩).carrier →ₗᵢ[ℝ]
      (a.model ⟨k, Nat.lt_succ_of_le hk⟩).carrier) h
    (fun {k} f hk => (a.adjacent ⟨k, Nat.lt_of_succ_le hk⟩).comp
      (f ((Nat.le_succ k).trans hk))) (fun _ => LinearIsometry.id) hj

@[simp]
theorem boundedPath_self {j : ℕ} (hj : j ≤ n) :
    a.boundedPath (le_rfl : j ≤ j) hj = LinearIsometry.id := by
  rw [boundedPath, Nat.leRecOn_self]

theorem boundedPath_succ {i j : ℕ} (h : i ≤ j) (hj : j < n) :
    a.boundedPath (h.trans (Nat.le_succ j)) (Nat.succ_le_of_lt hj) =
      (a.adjacent ⟨j, hj⟩).comp (a.boundedPath h hj.le) := by
  rw [boundedPath, Nat.leRecOn_succ h]
  rfl

@[simp]
theorem boundedPath_adjacent {j : ℕ} (hj : j < n) :
    a.boundedPath (Nat.le_succ j) (Nat.succ_le_of_lt hj) = a.adjacent ⟨j, hj⟩ := by
  rw [boundedPath_succ a le_rfl hj, boundedPath_self]
  rfl

theorem chartIsometryComp_heq {A B C A' B' C' : Space ℝ}
    (hA : A = A') (hB : B = B') (hC : C = C')
    {g : B.carrier →ₗᵢ[ℝ] C.carrier} {f : A.carrier →ₗᵢ[ℝ] B.carrier}
    {g' : B'.carrier →ₗᵢ[ℝ] C'.carrier} {f' : A'.carrier →ₗᵢ[ℝ] B'.carrier}
    (hg : HEq g g') (hf : HEq f f') : HEq (g.comp f) (g'.comp f') := by
  subst A' B' C'
  cases hg
  cases hf
  rfl

theorem chartIsometryId_heq {A B : Space ℝ} (h : A = B) :
    HEq (LinearIsometry.id : A.carrier →ₗᵢ[ℝ] A.carrier)
      (LinearIsometry.id : B.carrier →ₗᵢ[ℝ] B.carrier) := by
  cases h
  rfl

theorem paddedPath_heq_boundedPath {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) :
    HEq (a.paddedPath h) (a.boundedPath h hj) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [paddedPath_self, boundedPath_self]
    exact chartIsometryId_heq (a.paddedModel_of_le hj)
  | succ j h ih =>
    have hj' : j < n := Nat.lt_of_succ_le hj
    rw [paddedPath_succ a h, boundedPath_succ a h hj']
    exact chartIsometryComp_heq (a.paddedModel_of_le (h.trans hj'.le)) (a.paddedModel_of_le hj'.le)
      (a.paddedModel_of_le hj) (a.paddedAdjacent_of_lt hj') (ih hj'.le)

theorem boundedPath_append_earlier (B : Space ℝ) (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) {i j : ℕ}
    (h : i ≤ j) (hj : j ≤ n) :
    HEq ((a.append B hB e).boundedPath h (hj.trans (Nat.le_succ n))) (a.boundedPath h hj) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [boundedPath_self, boundedPath_self]
    exact chartIsometryId_heq (a.append_model_earlier B hB e ⟨i, Nat.lt_succ_of_le hj⟩)
  | succ j h ih =>
    have hj' : j < n := Nat.lt_of_succ_le hj
    rw [boundedPath_succ _ h (hj'.trans (Nat.lt_succ_self n)), boundedPath_succ a h hj']
    exact chartIsometryComp_heq
      (a.append_model_earlier B hB e ⟨i, Nat.lt_succ_of_le (h.trans hj'.le)⟩)
      (a.append_model_earlier B hB e ⟨j, Nat.lt_succ_of_le hj'.le⟩)
      (a.append_model_earlier B hB e ⟨j + 1, Nat.lt_succ_of_le hj⟩)
      (a.append_adjacent_earlier B hB e ⟨j, hj'⟩) (ih hj'.le)

theorem boundedPath_append_last (B : Space ℝ) (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) {i : ℕ} (hi : i ≤ n) :
    HEq ((a.append B hB e).boundedPath (hi.trans (Nat.le_succ n)) le_rfl)
      (e.comp (a.boundedPath hi le_rfl)) := by
  rw [boundedPath_succ _ hi (Nat.lt_succ_self n)]
  exact chartIsometryComp_heq (a.append_model_earlier B hB e ⟨i, Nat.lt_succ_of_le hi⟩)
    (a.append_model_earlier B hB e (Fin.last n)) (a.append_model_last B hB e)
    (a.append_adjacent_last B hB e) (a.boundedPath_append_earlier B hB e hi le_rfl)

end FiniteChartHistory

end ScalarPlusNuclear.Proofs
