import ScalarPlusNuclear.Proofs.ConstructionCompletion

noncomputable section

namespace ScalarPlusNuclear.Proofs

variable (A : ℕ → Space ℝ) (f : ∀ n, (A n).carrier →ₗᵢ[ℝ] (A (n + 1)).carrier)

/-- Compose an isometric sequence from one level to a later level. -/
def sequentialIsometry {i j : ℕ} (h : i ≤ j) : (A i).carrier →ₗᵢ[ℝ] (A j).carrier :=
  Nat.leRecOn h (fun {n} e => (f n).comp e)
    (LinearIsometry.id : (A i).carrier →ₗᵢ[ℝ] (A i).carrier)

@[simp]
theorem sequentialIsometry_self (i : ℕ) :
    sequentialIsometry A f (le_rfl : i ≤ i) = LinearIsometry.id := by
  rw [sequentialIsometry, Nat.leRecOn_self]

theorem sequentialIsometry_succ {i j : ℕ} (h : i ≤ j) :
    sequentialIsometry A f (h.trans (Nat.le_succ j)) =
      (f j).comp (sequentialIsometry A f h) := by
  simp only [sequentialIsometry, Nat.leRecOn_succ h]

@[simp]
theorem sequentialIsometry_adjacent (n : ℕ) :
    sequentialIsometry A f (Nat.le_succ n) = f n := by
  rw [sequentialIsometry_succ A f le_rfl, sequentialIsometry_self]
  rfl

theorem sequentialIsometry_trans {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    (sequentialIsometry A f h').comp (sequentialIsometry A f h) =
      sequentialIsometry A f (h.trans h') := by
  induction k, h' using Nat.le_induction with
  | base => simp
  | succ k h' ih =>
    rw [sequentialIsometry_succ A f h', sequentialIsometry_succ A f (h.trans h')]
    exact congrArg ((f k).comp) ih

instance sequentialIsometry_directed :
    DirectedSystem (fun i => (A i).carrier)
      (fun i j h => sequentialIsometry A f (i := i) (j := j) h) where
  map_self i x := by rw [sequentialIsometry_self]; rfl
  map_map _ _ _ hij hjk x :=
    DFunLike.congr_fun (sequentialIsometry_trans A f hij hjk) x

theorem exists_sequential_completion :
    ∃ (X : Space ℝ) (I : ∀ n, (A n).carrier →ₗᵢ[ℝ] X.carrier),
      (∀ n x, I (n + 1) (f n x) = I n x) ∧
      Dense {z : X.carrier | ∃ n x, I n x = z} := by
  obtain ⟨X, I, hI, hdense⟩ := exists_isometric_completion A
    (fun i j h => sequentialIsometry A f (i := i) (j := j) h)
  exact ⟨X, I, fun n x => by simpa using hI n (n + 1) (Nat.le_succ n) x, hdense⟩

end ScalarPlusNuclear.Proofs
