import ColdStartV13.V0808GainSideAnalytic
import ColdStartV13.V0806FixedLengthRegularity
import ColdStartV13.V0808GainNativeCanonicalSplit

/-! The prior normalized logarithm and the actual compact finite
precision density both use the uniquely chosen old phase and chart.
All per-precision analytic Regular directions are discharged here. -/
namespace ColdStartV13.V0808GainFixedLengthSideAnalytic
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitTerminalAllNodeFiniteJets (FiniteJet)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitPositionMixedScore (posScore)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.V0808GainUpperSideThinLog (conditionalLog sidePotential)
open ColdStartV13.V0808GainConditionalHaar.NativeConditional (sideTotal sideTotal_pos)
open ColdStartV13.V0808PaidGainHessian (prior)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open scoped ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)

theorem actual (C : Data d) (H : C.H=h+1)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p C.H)
    {s p r : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hr : 0<r) (hr₁ : r≤1)
    (E : S C≃S C) (hJets : ∀n,FiniteJet n (E:S C→S C) ∧ FiniteJet n (E.symm:S C→S C))
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (D : A C→L[ℝ]X) (j : Fin (M C.p h)) (side : A C) :
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history step
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history step).1
    let β := precisionGain p
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let f := obs E (raw k b)
    (momentumObservedLaw Λ β (√(1-β^2))).map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    let J := sidePotential (prior C) (r^2) D side
    let U := conditionalLog (prior C) (r^2) D j side f (sideTotal j side f)
    observed Λ ζ s p H E=densityLaw (vol d (M C.p h)) f ∧
      ContDiff ℝ 4 U ∧ C1Poly (fderiv ℝ U) ∧ ContDiff ℝ 2 (posScore U) ∧
      C1Poly (posScore U) ∧ ∃b'>0,∃A'≥0,∀z : X×X,
        Real.exp (-J z.1)*(stdDensity z.2*Real.exp (U z))≤A'*Real.exp (-b'*‖z‖^2) := by
  intro ξ Λ hΛ β b f hK J U
  obtain ⟨_,_,_,g,hg,hG,hPoly⟩ :=
    V0806FixedLengthRegularity.raw_actual C H history step ζ hs hp k hk hkP hK
  obtain ⟨hObs,hP,_,hT,_,_⟩ :=
    V0806FixedLengthRegularity.actual C H history step ζ hs hp E hJets k hk hkP hK
  obtain ⟨hL,hLP⟩ := V0808GainSideAnalytic.log_transport (raw k b) g hg hG (hPoly 2)
    E (fun i=>(hJets i).1) (fun i=>(hJets i).2)
  obtain ⟨hC,C₀,A₀,b₀,_,_,hC₀,_,hb₀,_,_,hUpper,_,_⟩ := hT
  have hM := sideTotal_pos j side f hC.continuous hP hC₀ hb₀ hUpper
  have hJ := V0808GainSideAnalytic.reference C hr hr₁ D side
  exact ⟨hObs,V0808GainSideAnalytic.conditional (prior C) (r^2) D j side f hP hL hLP
    hM hC₀.le hb₀ hUpper hJ.1 hJ.2.2.1⟩

end
end ColdStartV13.V0808GainFixedLengthSideAnalytic
#assert_standard_axioms ColdStartV13.V0808GainFixedLengthSideAnalytic.actual
#print axioms ColdStartV13.V0808GainFixedLengthSideAnalytic.actual
