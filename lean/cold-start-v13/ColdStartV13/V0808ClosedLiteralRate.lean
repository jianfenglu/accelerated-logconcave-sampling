import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ClosedNativeProduct
import ColdStartV13.VisitPhysicalTimeFluxPriced
import ColdStartV13.VisitFiniteSparePair

/-! The actual interior derivative of the literal initial score
pairing with the same closed chart and the same raw likelihood. The
signed derivative is the Eulerian column payoff from the manuscript. -/
namespace ColdStartV13.V0808ClosedLiteralRate
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped Topology BigOperators
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (vol)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808ClosedNativeChart (slice root)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.V0808ClosedNativeProduct (joint output positionDir spareDir)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitInitialReferencePDE (rdens initVel)
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.VisitRelativePairAdjoint (post)
open ColdStartV13.VisitTimeChartJacobi (adv vel)
open ColdStartV13.VisitMovingChartControls (Controls)
open ColdStartV13.VisitActualMovingChartControls (IntTime closed_mem)
open ColdStartV13.VisitDensityRatioCalculus (RatioTwo)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitSparePhysical (basis_unit)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d
local notation "I" => Icc (0:ℝ) (1/2)

def rate (C : Data d) (P : Measure X) (f : S→ℝ) (α : ℝ) (μ : Measure S)
    (e : ℝ→S≃S) (t : ℝ) : ℝ :=
  let R := root (d:=d) (n:=n)
  let q := rdens P R t
  let L := fun y=>Real.log (obs (e t) f y)-Real.log (q y)
  let B := initVel (logDensity P (1-t^2)) R t
  let V := fun y=>adv (joint C) (e t) t y-B y
  ∫ y,∑ i : Fin d,post q L B V (positionDir i) 0 (spareDir α i) 0 y ∂μ.map (slice C t)

theorem actual (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (f : S→ℝ) (hf : RatioTwo f) (α : ℝ) (μ : Measure S) (hM : HasMoment μ)
    (hμ : μ=densityLaw (vol d (n+1)) f)
    (e : ℝ→S≃S) (he : ∀ t∈I,∀y,e t y=slice C t y)
    (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/2)) :
    HasDerivAt (fun r=>∫ y,output P f α r (e r) y ∂μ.map (slice C r))
      (rate C P f α μ e t) t := by
  let R := root (d:=d) (n:=n)
  let T := joint (n:=n) C
  let V := fun s : IntTime=>vel T s.val
  let e₀ := fun s : IntTime=>e s.val
  have hA : 90≤C.A := by have := C.hA;omega
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit _)
  have hT : ContDiff ℝ 3 T := V0808ClosedNativeMotion.actual C
  have hEq (s : ℝ) (hs : s∈IntTime) (z : S) : e s z=T (s,z) :=
    he s ⟨hs.1.le,hs.2.le⟩ z
  have hc : Controls e₀ V := VisitActualMovingChartControls.actual hA C.k16 rfl C.cut
    C.hk C.hsc C.hU C.hlip C.x₀ C.hmode R hR e₀ (fun s=>hEq s.val s.property)
  let L := fun r y=>Real.log (obs (e r) f y)-logRef P (r,y)
  let B := initVel (logDensity P (1-t^2)) R t
  let W := fun y=>adv T (e t) t y-B y
  let ν := fun r=>μ.map (slice C r)
  let g := fun (i : Fin d) y=>post (rdens P R t) (L t) B W (positionDir i) 0 (spareDir α i) 0 y
  let p := fun (i : Fin d) s y=>dir (L s) (positionDir i) y*dir (L s) (spareDir α i) y
  have hν : ν=(fun r=>(densityLaw (vol d (n+1)) f).map (slice C r)) := by
    unfold ν
    rw [hμ]
  have h (i : Fin d) : HasDerivAt (fun s=>∫ y,p i s y ∂ν s) (∫ y,g i y ∂ν t) t ∧
      Integrable (g i) (ν t) ∧ ∀ᶠs in 𝓝 t,Integrable (p i s) (ν s) := by
    have hM' : HasMoment (densityLaw (vol d (n+1)) f) := hμ ▸ hM
    have H := VisitPhysicalTimeFluxPriced.flux R hR P T hT e hEq hc f hf hM'
      (fun _=>positionDir i) (fun _=>spareDir α i) t ht contDiffAt_const contDiffAt_const
    dsimp only at H
    simp only [deriv_const'] at H
    rw [hν]
    exact H
  exact VisitFiniteSparePair.sum_expect ν p g t h

end
end ColdStartV13.V0808ClosedLiteralRate

#assert_standard_axioms ColdStartV13.V0808ClosedLiteralRate.actual
#print axioms ColdStartV13.V0808ClosedLiteralRate.actual
