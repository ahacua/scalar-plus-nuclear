import ScalarPlusNuclear.Proofs.SequentialIsometries

noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- Finite models of the charts, with their isometric inclusions in order. -/
structure FiniteChartHistory (n : ℕ) where
  model : Fin (n + 1) → Space ℝ
  finite : ∀ i, FiniteDimensional ℝ (model i).carrier
  adjacent : ∀ i : Fin n, (model i.castSucc).carrier →ₗᵢ[ℝ] (model i.succ).carrier

namespace FiniteChartHistory

def chartIsometryCast {A B C D : Space ℝ} (h₁ : A = C) (h₂ : B = D)
    (f : A.carrier →ₗᵢ[ℝ] B.carrier) : C.carrier →ₗᵢ[ℝ] D.carrier := by
  cases h₁
  cases h₂
  exact f

theorem chartIsometryCast_heq {A B C D : Space ℝ} (h₁ : A = C) (h₂ : B = D)
    (f : A.carrier →ₗᵢ[ℝ] B.carrier) : HEq (chartIsometryCast h₁ h₂ f) f := by
  cases h₁
  cases h₂
  rfl

def initial (A : Space ℝ) (hA : FiniteDimensional ℝ A.carrier) : FiniteChartHistory 0 where
  model := fun _ => A
  finite := fun _ => hA
  adjacent := Fin.elim0

private def appendModel {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ) :
    Fin (n + 2) → Space ℝ :=
  Fin.lastCases B a.model

@[simp] private theorem appendModel_earlier {n : ℕ} (a : FiniteChartHistory n)
    (B : Space ℝ) (i : Fin (n + 1)) : appendModel a B i.castSucc = a.model i := by
  exact Fin.lastCases_castSucc i

@[simp] private theorem appendModel_last {n : ℕ} (a : FiniteChartHistory n)
    (B : Space ℝ) : appendModel a B (Fin.last (n + 1)) = B := by
  exact Fin.lastCases_last

def append {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) : FiniteChartHistory (n + 1) where
  model := appendModel a B
  finite i := Fin.lastCases
    (motive := fun i => FiniteDimensional ℝ (appendModel a B i).carrier)
    (cast (congrArg (fun C : Space ℝ => FiniteDimensional ℝ C.carrier)
      (appendModel_last a B).symm) hB)
    (fun i => cast (congrArg (fun C : Space ℝ => FiniteDimensional ℝ C.carrier)
      (appendModel_earlier a B i).symm) (a.finite i)) i
  adjacent i := Fin.lastCases
    (motive := fun i => (appendModel a B i.castSucc).carrier →ₗᵢ[ℝ]
      (appendModel a B i.succ).carrier)
    (chartIsometryCast (appendModel_earlier a B (Fin.last n)).symm
      (appendModel_last a B).symm e)
    (fun i => chartIsometryCast (appendModel_earlier a B i.castSucc).symm
      (appendModel_earlier a B i.succ).symm (a.adjacent i)) i

@[simp]
theorem append_model_earlier {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) (i : Fin (n + 1)) :
    (a.append B hB e).model i.castSucc = a.model i := appendModel_earlier a B i

@[simp]
theorem append_model_last {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) :
    (a.append B hB e).model (Fin.last (n + 1)) = B := appendModel_last a B

theorem append_adjacent_earlier {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) (i : Fin n) :
    HEq ((a.append B hB e).adjacent i.castSucc) (a.adjacent i) := by
  unfold append
  simp only [Fin.lastCases_castSucc]
  exact chartIsometryCast_heq _ _ _

theorem append_adjacent_last {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) :
    HEq ((a.append B hB e).adjacent (Fin.last n)) e := by
  unfold append
  simp only [Fin.lastCases_last]
  exact chartIsometryCast_heq _ _ _

end FiniteChartHistory

end ScalarPlusNuclear.Proofs
