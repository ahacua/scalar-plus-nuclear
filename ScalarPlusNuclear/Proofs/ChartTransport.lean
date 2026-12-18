import ScalarPlusNuclear.Main
import ScalarPlusNuclear.Proofs.ConstructionTransport

noncomputable section

namespace ScalarPlusNuclear.Proofs

theorem acBlock_cast_heq {d d' : ℕ} (h : d = d') (b : ACBlock d) :
    HEq (cast (congrArg ACBlock h) b) b := by
  cases h
  rfl

theorem chartMap_cast_heq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Space ℝ} (h : A = B) (J : V →L[ℝ] A.carrier) :
    HEq (h ▸ J : V →L[ℝ] B.carrier) J := by
  cases h
  rfl

theorem chartIsometry_comp_continuous_heq {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {A B A' B' : Space ℝ}
    (hA : A = A') (hB : B = B')
    {I : A.carrier →ₗᵢ[ℝ] B.carrier} {I' : A'.carrier →ₗᵢ[ℝ] B'.carrier}
    {J : V →L[ℝ] A.carrier} {J' : V →L[ℝ] A'.carrier}
    (hI : HEq I I') (hJ : HEq J J') :
    HEq (I.toContinuousLinearMap.comp J) (I'.toContinuousLinearMap.comp J') := by
  subst A' B'
  cases hI
  cases hJ
  rfl

theorem chartStageList_transport {A A' : Space ℝ} {n : ℕ} (hA : A = A')
    {entries : ℕ → Entry A.carrier n} {entries' : ℕ → Entry A'.carrier n}
    (he : ∀ k, HEq (entries k) (entries' k)) (hl : StageList ⊤ entries) :
    StageList ⊤ entries' := by
  subst A'
  have h : entries = entries' := funext (fun k => eq_of_heq (he k))
  exact h ▸ hl

theorem chartHilbertSum_transport {A B A' B' : Space ℝ} {d : ℕ}
    (hA : A = A') (hB : B = B')
    {I : A.carrier →ₗᵢ[ℝ] B.carrier} {I' : A'.carrier →ₗᵢ[ℝ] B'.carrier}
    {J : Hilb ℝ d →L[ℝ] B.carrier} {J' : Hilb ℝ d →L[ℝ] B'.carrier}
    (hI : HEq I I') (hJ : HEq J J')
    (hsum : ∀ x y, ‖I x + J y‖ = ‖x‖ + ‖y‖)
    (hspan : LinearMap.range I.toLinearMap ⊔ LinearMap.range J.toLinearMap = ⊤) :
    (∀ x y, ‖I' x + J' y‖ = ‖x‖ + ‖y‖) ∧
      LinearMap.range I'.toLinearMap ⊔ LinearMap.range J'.toLinearMap = ⊤ := by
  subst A' B'
  cases hI
  cases hJ
  exact ⟨hsum, hspan⟩

theorem chartQuotientStep_transport_maps {E P Q E' P' Q' : Space ℝ} {n : ℕ} {η : ℝ}
    (hE : E = E') (hP : P = P') (hQ : Q = Q')
    {e : Entry E.carrier n} {e' : Entry E'.carrier n}
    {b : ACBlock e.d} {b' : ACBlock e'.d}
    {A : E.carrier →ₗᵢ[ℝ] Q.carrier} {A' : E'.carrier →ₗᵢ[ℝ] Q'.carrier}
    {I : P.carrier →ₗᵢ[ℝ] Q.carrier} {I' : P'.carrier →ₗᵢ[ℝ] Q'.carrier}
    {J : Hilb ℝ (2 * n) →L[ℝ] Q.carrier} {J' : Hilb ℝ (2 * n) →L[ℝ] Q'.carrier}
    (hA : HEq A A') (hI : HEq I I') (hJ : HEq J J') (he : HEq e e') (hb : HEq b b')
    (hs : QuotientStep η b ((entryMap A e).operator J)
      (LinearMap.range I.toLinearMap) ⊤) :
    QuotientStep η b' ((entryMap A' e').operator J')
      (LinearMap.range I'.toLinearMap) ⊤ := by
  subst E' P' Q'
  cases hA
  cases hI
  cases hJ
  cases he
  cases hb
  exact hs

theorem chartQuotientStep_transport {E P Q E' P' Q' : Space ℝ} {n : ℕ} {η : ℝ}
    (hE : E = E') (hP : P = P') (hQ : Q = Q')
    {e : Entry E.carrier n} {e' : Entry E'.carrier n}
    {b : ACBlock e.d} {b' : ACBlock e'.d}
    {A : E.carrier →ₗᵢ[ℝ] P.carrier} {A' : E'.carrier →ₗᵢ[ℝ] P'.carrier}
    {I : P.carrier →ₗᵢ[ℝ] Q.carrier} {I' : P'.carrier →ₗᵢ[ℝ] Q'.carrier}
    {J : Hilb ℝ (2 * n) →L[ℝ] P.carrier} {J' : Hilb ℝ (2 * n) →L[ℝ] P'.carrier}
    (hA : HEq A A') (hI : HEq I I') (hJ : HEq J J') (he : HEq e e') (hb : HEq b b')
    (hs : QuotientStep η b
      ((entryMap (I.comp A) e).operator (I.toContinuousLinearMap.comp J))
      (LinearMap.range I.toLinearMap) ⊤) :
    QuotientStep η b'
      ((entryMap (I'.comp A') e').operator (I'.toContinuousLinearMap.comp J'))
      (LinearMap.range I'.toLinearMap) ⊤ := by
  have hIA : HEq (I.comp A) (I'.comp A') := by
    subst E' P' Q'
    cases hA
    cases hI
    rfl
  exact chartQuotientStep_transport_maps hE hP hQ hIA hI
    (chartIsometry_comp_continuous_heq hP hQ hI hJ) he hb hs

end ScalarPlusNuclear.Proofs
