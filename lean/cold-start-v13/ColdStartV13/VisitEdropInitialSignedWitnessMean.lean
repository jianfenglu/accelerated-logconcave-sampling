import ColdStartV13.VisitEdropInitialSignedSetup
import ColdStartV13.VisitEdropInitialRawConditional
import ColdStartV13.VisitInitialEntropySignedWitnessCompare

namespace ColdStartV13.VisitEdropInitialSignedSetup.Setup
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitRawLogPrice
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitOuterArithmetic ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitInitialPhysicalFields
open ColdStartV13.VisitActualCurvePositive ColdStartV13.VisitInitialEntropySignedWitnessCompare
open ColdStartV13.VisitController ColdStartV13.VisitTerminalAllLabels
noncomputable section
variable {d h : ℕ}

def nativeQ (q : Setup d h) (k : Joint (Space d)→ℝ) (e : ℝ→q.M≃q.M) : ℝ :=
  signedQ q.C.p q.law q.ref q.root q.chart q.coeff q.length q.b k e

theorem raw_source (q : Setup d h) (hξ : 0<q.ξ) (hw : 10≤q.w)
    {e : ℝ→q.M≃q.M} {f : q.M→ℝ} {k : Joint (Space d)→ℝ}
    (H : q.Witness e f k) : q.good k ∧ q.canonical k := by
  have h₀ (j : Fin q.n) : 0≤q.ζ j := zero_le_one
  have h₁ (j : Fin q.n) : q.ζ j≤1 := le_rfl
  obtain ⟨hK,_,hZ⟩ := VisitEdropInitialRawConditional.actual q.C.frame q.depth hξ q.history q.jstep
      (h+1) q.nw q.time q.C.p1 q.g₁ q.g₂ (paths q.C.p h) (paths_inj q.C.p h)
      q.ζ h₀ h₁ hw k H.smooth H.pos H.exact_raw
  have hr : ∀ᵐ y ∂q.law,rawZ k q.w q.b₀ y=
      VisitEdropInitialConditionalMarks.sourceZ q.phase q.w (rawRead q.b₀ y) := hZ
  change q.good k ∧ (∀ᵐ y ∂q.law,rawZ k q.w q.b y=
    VisitEdropInitialConditionalMarks.sourceZ q.phase q.w (rawRead q.b y))
  exact ⟨hK,q.same_column ▸ hr⟩

theorem gauge_eq (q : Setup d h)
    {e : ℝ→q.M≃q.M} {f : q.M→ℝ} {k : Joint (Space d)→ℝ}
    (H : q.Witness e f k) : q.gauge f e=q.nativeQ k e := by
  let m := vol d (q.n+1)
  let : m.IsAddHaarMeasure := by dsimp [m,vol]; infer_instance
  have h := raw_jets k H.smooth H.pos q.b₀
  have hf : f=raw k q.b₀ :=
    density_unique m f (raw k q.b₀) H.ratios.smooth.continuous h.1.continuous
      (fun y=>(H.ratios.pos y).le) (fun y=>(h.2 y).le) (H.density.symm.trans H.exact_raw)
  calc
    q.gauge f e=q.gauge (raw k q.b) e :=
      congrArg (fun a=>q.gauge a e) (hf.trans (congrArg (raw k) q.same_column))
    _ = _ := rfl

/-- An arbitrary certified version of the same positive phase
likelihood has the identical physical signed test and normalized mark. -/
theorem core (q : Setup d h) (hξ : 0<q.ξ) (hw : 10≤q.w) (k : Joint (Space d)→ℝ)
    (hC : ContDiff ℝ 2 k) (hP : ∀y,0<k y) (hK : q.good k) :
    ∃ e : ℝ→q.M≃q.M,(∀t∈IntTime,∀y,e t y=q.chart (t,y)) ∧
      q.canonical k ∧ q.nativeQ k e=q.leading k := by
  obtain ⟨e,f,k',H⟩ := q.witness hξ hw
  obtain ⟨hK',hZ⟩ := q.raw_source hξ hw H
  have hKsame : densityLaw (stdGaussian (Joint (Space d))) k'=
      densityLaw (stdGaussian (Joint (Space d))) k := by
    unfold good at hK' hK
    exact hK'.symm.trans hK
  have hk : k'=k := VisitInitialEntropyRawLikelihood.phase_unique k' k H.smooth.continuous hC.continuous
    (fun y=>(H.pos y).le) (fun y=>(hP y).le) hKsame
  subst k'
  exact ⟨e,H.chart,hZ,(q.gauge_eq H).symm.trans H.signed⟩

end
end ColdStartV13.VisitEdropInitialSignedSetup.Setup
#print axioms ColdStartV13.VisitEdropInitialSignedSetup.Setup.raw_source
#print axioms ColdStartV13.VisitEdropInitialSignedSetup.Setup.gauge_eq
#print axioms ColdStartV13.VisitEdropInitialSignedSetup.Setup.core
