import ColdStartV13.V0808MixedT4SignedNativeRows
import ColdStartV13.V0808MixedT4SignedNativeAdjointAverage
import ColdStartV13.VisitMatrixPositionCutoff
import ColdStartV13.VisitSelectedSpectralTransport

/-! Bind the averaged reference row to the adjoint of the exact clock
selected operator. Equality is local in position, so derivatives of the
two sides agree without asserting an all-position conull set. -/
namespace ColdStartV13.V0808MixedT4SignedNativeSelectedAdjoint
open Set Filter Finset MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped BigOperators ENNReal MeasureTheory RealInnerProductSpace Gradient Topology
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitActualMatrixAdjoint (std std_eq)
open ColdStartV13.GaussianSobolev (partialD)
open ColdStartV13.WeightedRowBochner (adjoint)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv)
open ColdStartV13.VisitPositionClockMarker (selectedBlock retainedBlock)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitOUPositionAdjoint (projectedPositionRows)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedT4NativeQ (w)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen)
open ColdStartV13.V0808MixedT4RawScalarTape (lowerWindow)
open ColdStartV13.V0808MixedT4SignedNativeRows (row)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => X→L[ℝ]X
local notation "e" => std (I:=Fin d)

theorem scalar_bump (a : ℝ) (ψ : ℝ→ℝ) (hm : Measurable ψ) (hn : ∀ p,0≤ψ p)
    (F : ℝ×X→ℝ) :
    (∫ q,F q ∂(bumpLaw a ψ).prod (stdGaussian X)) =
      ∫ q : ℝ×X,ψ q.1*F q ∂(lowerWindow a).prod (stdGaussian X) := by
  unfold bumpLaw
  rw [prod_withDensity_left hm.ennreal_ofReal]
  have hM : Measurable (fun q : ℝ×X=>(ψ q.1).toNNReal) :=
    (hm.comp measurable_fst).real_toNNReal
  change (∫ q,F q ∂((lowerWindow a).prod (stdGaussian X)).withDensity
    (fun q=>((ψ q.1).toNNReal:ℝ≥0∞)))=_
  rw [integral_withDensity_eq_integral_smul hM]
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (hn _),smul_eq_mul]

def selectedRow (D : Inputs d) (E : D.Ambient≃D.Ambient) (t a v : ℝ)
    (ψ : ℝ→ℝ) (b : D.Erased) (o : X) (x : X) : Op :=
  (chosen D E (x,b)).adjoint.comp (selectedBlock (w D E t b) D.retainedMass a v ψ o x)

theorem row_adjoint (D : Inputs d) (E : D.Ambient≃D.Ambient) (t a v : ℝ)
    (ψ : ℝ→ℝ) (hm : Measurable ψ) (hn : ∀ p,0≤ψ p)
    (b : D.Erased) (o x : X) (i j : Fin d)
    (hI : ∀ᶠ y in 𝓝 x,Integrable (retainedBlock (w D E t b) D.retainedMass v o y)
      ((bumpLaw a ψ).prod (stdGaussian X))) :
    adjoint (D.heatField t b) i (fun y=>∫ q : ℝ×X,
      projectedPositionRows ψ (ouPrecisionClock D.retainedMass v)
        (fun z p g=>row D E t p b i j (z,g)) o y q ∂(lowerWindow a).prod (stdGaussian X)) x=
      adjoint (D.heatField t b) i (fun y=>inner ℝ (e j) (selectedRow D E t a v ψ b o y (e i))) x := by
  let Γ := stdGaussian X
  let ρ := lowerWindow a
  let ζ := bumpLaw a ψ
  let W := w D E t b
  let c := D.retainedMass
  let P := fun y=>∫ q : ℝ×X,
    projectedPositionRows ψ (ouPrecisionClock c v)
      (fun z p g=>row D E t p b i j (z,g)) o y q ∂ρ.prod Γ
  let Q := fun y=>inner ℝ (e j) (selectedRow D E t a v ψ b o y (e i))
  have hEq : P =ᶠ[𝓝 x] Q := by
    filter_upwards [hI] with y hy
    let L : Op→L[ℝ]ℝ := ((innerSL ℝ (e j)).comp (chosen D E (y,b)).adjoint).comp
      (ContinuousLinearMap.apply ℝ X (e i))
    let R := retainedBlock W c v o y
    change (∫ q : ℝ×X,ψ q.1*L (R q) ∂ρ.prod Γ)=_
    calc
      _ = ∫ q,L (R q) ∂ζ.prod Γ := (scalar_bump a ψ hm hn (fun q=>L (R q))).symm
      _ = L (∫ q,R q ∂ζ.prod Γ) := L.integral_comp_comm hy
      _ = _ := rfl
  change adjoint (D.heatField t b) i P x=adjoint (D.heatField t b) i Q x
  unfold WeightedRowBochner.adjoint partialD
  rw [hEq.eq_of_nhds,hEq.fderiv_eq]

theorem coordinate_div (J : X→ℝ) (R : X→Op) (hR : Differentiable ℝ R)
    (x f : X) :
    (∑ j : Fin d,inner ℝ (e j) f*
      ∑ i : Fin d,adjoint J i (fun y=>inner ℝ (e j) (R y (e i))) x)=
      inner ℝ f (localDiv e (gradient J) R x) := by
  have hCoord (j : Fin d) :
      (∑ i : Fin d,adjoint J i (fun y=>inner ℝ (e j) (R y (e i))) x)=
        inner ℝ (e j) (localDiv e (gradient J) R x) := by
    unfold localDiv
    change _=(innerSL ℝ (e j)) (∑ i : Fin d,_)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    let L : Op→L[ℝ]ℝ := (innerSL ℝ (e j)).comp (ContinuousLinearMap.apply ℝ X (e i))
    have hd : HasFDerivAt (fun y=>inner ℝ (e j) (R y (e i))) (L.comp (fderiv ℝ R x)) x :=
      L.hasFDerivAt.comp x (hR x).hasFDerivAt
    have hJ : partialD i J x=inner ℝ (gradient J x) (e i) := by
      rw [inner_gradient_left,std_eq]; rfl
    have hD : partialD i (fun y=>inner ℝ (e j) (R y (e i))) x=
        L (fderiv ℝ R x (e i)) := by
      unfold partialD
      rw [←std_eq,hd.fderiv]; rfl
    unfold WeightedRowBochner.adjoint
    rw [hJ,hD,map_sub,map_smul,smul_eq_mul]; rfl
  simp_rw [hCoord]
  calc
    _ = ∑ j : Fin d,inner ℝ f (e j)*inner ℝ (e j) (localDiv e (gradient J) R x) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun b : ℝ=>b*inner ℝ (e j) (localDiv e (gradient J) R x))
        (real_inner_comm _ _)
    _ = _ := (std (I:=Fin d)).sum_inner_mul_inner f (localDiv e (gradient J) R x)

end
end ColdStartV13.V0808MixedT4SignedNativeSelectedAdjoint
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedNativeSelectedAdjoint.row_adjoint
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedNativeSelectedAdjoint.coordinate_div
