import ScalarPlusNuclear.Proofs.ChartSlot
import ScalarPlusNuclear.Proofs.FiniteChartHistory
import ScalarPlusNuclear.Proofs.HilbertChartStep

noncomputable section

namespace ScalarPlusNuclear.Proofs

open FiniteChartHistory

/-- The list and Hilbert map at each earlier stage come from its birth chart. -/
def ChartBirths {t : ℕ} (a : FiniteChartHistory t) : Prop :=
  ∀ n (hn : 0 < n) (ht : hilbertTime n < t),
    let i : Fin (t + 1) := ⟨hilbertTime n, by omega⟩
    let j : Fin (t + 1) := ⟨hilbertTime n + 1, by omega⟩
    (hilbertChartStep (a.model i) (a.finite i) hn).next = a.model j

theorem hilbertChartStep_next_congr {A B : Space ℝ} (h : A = B)
    (hA : FiniteDimensional ℝ A.carrier) (hB : FiniteDimensional ℝ B.carrier)
    {n : ℕ} (hn : 0 < n) :
    (hilbertChartStep A hA hn).next = (hilbertChartStep B hB hn).next := by
  subst B
  rfl

theorem chartBirths_initial (A : Space ℝ) (hA : FiniteDimensional ℝ A.carrier) :
    ChartBirths (initial A hA) := by
  intro n hn ht
  omega

theorem chartBirths_append {t : ℕ} {a : FiniteChartHistory t} (ha : ChartBirths a)
    (B : Space ℝ) (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last t)).carrier →ₗᵢ[ℝ] B.carrier)
    (hnew : ∀ n (hn : 0 < n), hilbertTime n = t →
      (hilbertChartStep (a.model (Fin.last t)) (a.finite (Fin.last t)) hn).next = B) :
    ChartBirths (a.append B hB e) := by
  intro n hn ht
  dsimp only
  by_cases hold : hilbertTime n < t
  · let i : Fin (t + 1) := ⟨hilbertTime n, by omega⟩
    let j : Fin (t + 1) := ⟨hilbertTime n + 1, by omega⟩
    change (hilbertChartStep ((a.append B hB e).model i.castSucc) _ hn).next =
      (a.append B hB e).model j.castSucc
    exact (hilbertChartStep_next_congr (a.append_model_earlier B hB e i) _ _ hn).trans
      ((ha n hn hold).trans (a.append_model_earlier B hB e j).symm)
  · have heq : hilbertTime n = t := by omega
    have hi : (⟨hilbertTime n, by omega⟩ : Fin (t + 2)) = (Fin.last t).castSucc := Fin.ext heq
    have hj : (⟨hilbertTime n + 1, by omega⟩ : Fin (t + 2)) = Fin.last (t + 1) :=
      Fin.ext (congrArg (· + 1) heq)
    have hm : (a.append B hB e).model ⟨hilbertTime n, by omega⟩ = a.model (Fin.last t) :=
      (congrArg (a.append B hB e).model hi).trans (a.append_model_earlier B hB e _)
    have hp : (a.append B hB e).model ⟨hilbertTime n + 1, by omega⟩ = B :=
      (congrArg (a.append B hB e).model hj).trans (a.append_model_last B hB e)
    exact (hilbertChartStep_next_congr hm _ _ hn).trans ((hnew n hn heq).trans hp.symm)

end ScalarPlusNuclear.Proofs
