import ColdStartV13.GainWeakDivergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Tested conditional adjoint transport. Conditional averages are actual
Mathlib conditional expectations for the observation σ-algebra. -/

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology InnerProduct

namespace ColdStartV13.ObservationAdjoint

noncomputable section

variable {X Y H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [mX : MeasurableSpace X] [mY : MeasurableSpace Y]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- Scalar- and vector-valued conditional adjoint pairings both reduce to
this exact observation pull-out and integral pushforward. -/
theorem conditional_pair_map (ν : Measure X) [IsFiniteMeasure ν] {Φ : X→Y} (hΦ : Measurable Φ)
    (k : Y→H→L[ℝ]ℝ) (hk : StronglyMeasurable k) (v : X→H) (hv : Integrable v ν)
    (hi : Integrable (fun x => k (Φ x) (v x)) ν)
    (P : Y→H) (hP : StronglyMeasurable P)
    (hCE : ν[v | MeasurableSpace.comap Φ mY] =ᵐ[ν] fun x => P (Φ x)) :
    (∫ x, k (Φ x) (v x) ∂ν) = ∫ y, k y (P y) ∂Measure.map Φ ν := by
  have hm : mY.comap Φ ≤ mX := hΦ.comap_le
  have hk' : StronglyMeasurable[mY.comap Φ] (fun x => k (Φ x)) :=
    hk.comp_measurable (comap_measurable Φ)
  have hi' := condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.apply ℝ ℝ (E:=H)).flip hk' hi hv
  have hRep : ν[fun x => k (Φ x) (v x) | mY.comap Φ] =ᵐ[ν] fun x => k (Φ x) (P (Φ x)) := by
    filter_upwards [hi',hCE] with x h₁ h₂
    have hh : ν[fun x => k (Φ x) (v x) | mY.comap Φ] x =
        k (Φ x) (ν[v | mY.comap Φ] x) := h₁
    rw [hh,h₂]
  have hMeas : AEStronglyMeasurable (fun y => k y (P y)) (Measure.map Φ ν) :=
    (ContinuousLinearMap.apply ℝ ℝ (E:=H)).flip.aestronglyMeasurable_comp₂
      hk.aestronglyMeasurable hP.aestronglyMeasurable
  rw [integral_map hΦ.aemeasurable hMeas,← integral_condExp hm]
  exact integral_congr_ae hRep

/-- One arbitrary output row of the first identity in Eq.
(transport-adjoint). Here `R = B-E`, `N` is the adjoint of that row, and
`PVec` is the conditional mean of `DΦ * N`. Supplying all output row
directions gives the displayed (N(DΦ)^T) convention. -/
theorem transport_adjoint_row (ν : Measure X) [IsFiniteMeasure ν]
    {Φ : X→Y} (hΦ : Measurable Φ) (hDΦ : Differentiable ℝ Φ)
    (R : X→ℝ) (N : X→X) (PR : Y→ℝ) (PVec : Y→Y)
    (hR : Integrable R ν) (hN : Integrable (fun z => fderiv ℝ Φ z (N z)) ν)
    (hPR : StronglyMeasurable PR) (hPVec : StronglyMeasurable PVec)
    (hCRE : ν[R | MeasurableSpace.comap Φ mY] =ᵐ[ν] fun z => PR (Φ z))
    (hCN : ν[(fun z => fderiv ℝ Φ z (N z)) | MeasurableSpace.comap Φ mY]
      =ᵐ[ν] fun z => PVec (Φ z))
    [CompleteSpace Y] (ψ : Y→ℝ) (hψ : Differentiable ℝ ψ)
    (hψm : StronglyMeasurable ψ) (hψDm : StronglyMeasurable (fderiv ℝ ψ))
    (hψR : Integrable (fun z => ψ (Φ z) * R z) ν)
    (hψN : Integrable (fun z => fderiv ℝ ψ (Φ z) (fderiv ℝ Φ z (N z))) ν)
    (hIn : (∫ z, ψ (Φ z) * R z ∂ν) = ∫ z, fderiv ℝ (ψ ∘ Φ) z (N z) ∂ν) :
    (∫ y, ψ y * PR y ∂Measure.map Φ ν) = ∫ y, fderiv ℝ ψ y (PVec y) ∂Measure.map Φ ν := by
  let s := fun y => (ContinuousLinearMap.mul ℝ ℝ) (ψ y)
  have hs : StronglyMeasurable s := (ContinuousLinearMap.mul ℝ ℝ).continuous.comp_stronglyMeasurable hψm
  have hLeft := conditional_pair_map ν hΦ s hs R hR hψR PR hPR hCRE
  have hRight := conditional_pair_map ν hΦ (fderiv ℝ ψ) hψDm _ hN hψN PVec hPVec hCN
  have hp (z : X) : fderiv ℝ (ψ ∘ Φ) z (N z) =
      fderiv ℝ ψ (Φ z) (fderiv ℝ Φ z (N z)) := by
    rw [fderiv_comp z (hψ _) (hDΦ _)]
    rfl
  simp_rw [hp] at hIn
  exact hLeft.symm.trans (hIn.trans hRight)

section Matrix

variable {I O V : Type*}
  [NormedAddCommGroup I] [InnerProductSpace ℝ I] [CompleteSpace I]
  [NormedAddCommGroup O] [InnerProductSpace ℝ O] [CompleteSpace O]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [mI : MeasurableSpace I] [mO : MeasurableSpace O]

/-- The full operator N(DΦ)ᵀ is conditionally averaged before taking
its row adjoint. The actual vector and operator conditional expectations
commute with evaluation on each output direction; no separate conditional
row assumptions are needed. -/
theorem transport_adjoint_matrix (ν : Measure I) [IsFiniteMeasure ν]
    {Φ : I→O} (hΦ : Measurable Φ) (hDΦ : Differentiable ℝ Φ)
    (R : I→V) (N : I→I→L[ℝ]V) (PR : O→V) (PN : O→O→L[ℝ]V)
    (hR : Integrable R ν)
    (hN : Integrable (fun z => (N z).comp (ContinuousLinearMap.adjoint (fderiv ℝ Φ z))) ν)
    (hPR : StronglyMeasurable PR) (hPN : StronglyMeasurable PN)
    (hCRE : ν[R | mO.comap Φ] =ᵐ[ν] fun z => PR (Φ z))
    (hCN : ν[(fun z => (N z).comp (ContinuousLinearMap.adjoint (fderiv ℝ Φ z))) | mO.comap Φ] =ᵐ[ν] fun z => PN (Φ z))
    (ψ : O→ℝ) (hψ : Differentiable ℝ ψ)
    (hψm : StronglyMeasurable ψ) (hψDm : StronglyMeasurable (fderiv ℝ ψ))
    (v : V)
    (hψR : Integrable (fun z => ψ (Φ z) * inner ℝ v (R z)) ν)
    (hψN : Integrable (fun z => fderiv ℝ ψ (Φ z) (fderiv ℝ Φ z (ContinuousLinearMap.adjoint (N z) v))) ν)
    (hIn : (∫ z, ψ (Φ z) * inner ℝ v (R z) ∂ν) =
      ∫ z, fderiv ℝ (ψ ∘ Φ) z (ContinuousLinearMap.adjoint (N z) v) ∂ν) :
    (∫ y, ψ y * inner ℝ v (PR y) ∂Measure.map Φ ν) =
      ∫ y, fderiv ℝ ψ y (ContinuousLinearMap.adjoint (PN y) v) ∂Measure.map Φ ν := by
  let T : V→L[ℝ]ℝ := innerSL ℝ v
  let L : (O→L[ℝ]V)→L[ℝ]O := (ContinuousLinearMap.apply ℝ O v).comp
    ((ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=O) (F:=V)).toContinuousLinearEquiv.toContinuousLinearMap)
  let N' := fun z => (N z).comp (ContinuousLinearMap.adjoint (fderiv ℝ Φ z))
  have hL (z : I) : L (N' z) = fderiv ℝ Φ z (ContinuousLinearMap.adjoint (N z) v) := by
    change ContinuousLinearMap.adjoint ((N z).comp (ContinuousLinearMap.adjoint (fderiv ℝ Φ z))) v = _
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
    rfl
  have hL' (z : O) : L (PN z) = ContinuousLinearMap.adjoint (PN z) v := rfl
  have hRE : ν[(T ∘ R) | mO.comap Φ] =ᵐ[ν] fun z => T (PR (Φ z)) := by
    refine (ContinuousLinearMap.comp_condExp_comm (m:=mO.comap Φ) hR T).symm.trans ?_
    filter_upwards [hCRE] with z hz using congrArg T hz
  have hNE : ν[(L ∘ N') | mO.comap Φ] =ᵐ[ν] fun z => L (PN (Φ z)) := by
    refine (ContinuousLinearMap.comp_condExp_comm (m:=mO.comap Φ) hN L).symm.trans ?_
    filter_upwards [hCN] with z hz using congrArg L hz
  have hEq : (L ∘ N') = fun z => fderiv ℝ Φ z (ContinuousLinearMap.adjoint (N z) v) := funext hL
  rw [hEq] at hNE
  simpa only [hL',T,innerSL_apply_apply,Function.comp_apply] using
    transport_adjoint_row ν hΦ hDΦ (T ∘ R) (fun z => ContinuousLinearMap.adjoint (N z) v) (T ∘ PR) (L ∘ PN)
      (T.integrable_comp hR) (hEq ▸ L.integrable_comp hN)
      (T.continuous.comp_stronglyMeasurable hPR) (L.continuous.comp_stronglyMeasurable hPN)
      hRE hNE ψ hψ hψm hψDm hψR hψN hIn

end Matrix

end
end ColdStartV13.ObservationAdjoint
