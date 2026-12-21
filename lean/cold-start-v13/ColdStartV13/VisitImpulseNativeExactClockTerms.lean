import ColdStartV13.VisitImpulseNativeExactClockInput
import ColdStartV13.VisitImpulseNativeStaticRootFiniteMean
import ColdStartV13.VisitImpulseNativeStaticNodeFiniteMean

namespace ColdStartV13.VisitImpulseNativeExactClockTerms
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitChartContinuity
open scoped BigOperators ProbabilityTheory
open ColdStartV13.VisitImpulseNativeEntropyClockTerms
open ColdStartV13.VisitImpulseNativeCompactDefectRead ColdStartV13.VisitImpulseNativeStaticRootPack
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitImpulseScheduledFibrePrice ColdStartV13.VisitImpulseInitialBlockRN
open ColdStartV13.InitialBlockCoordinates ColdStartV13.ExponentialSquareMoment
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitImpulseNativeCompactDefectRead ColdStartV13.VisitImpulseNativeStaticPhaseLog
open ColdStartV13.VisitImpulseCompactObservedRaw
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size


/-- The exact, deterministic original impulse law is bounded by the
full original signed clock sum at every auxiliary precision. The
projection and the defects no longer involve any arbitrary choice
of an unnamed ambient chart. -/
theorem actual (C : Data d) (hH : h+1=C.H) (hd : h≤C.k) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ w : ℝ) (hw : 10≤w) :
    let F := C.frame
    let Pbase := gibbs (scaledPotential C.U C.a)
    let p := C.p
    let nw := Wn p h
    let H := h+1
    let n₀ := (paddedRows p H nw g₁ g₂).length
    let ζ : Fin n₀→ℝ := fun _=>1
    let Λ := phaseLaw F h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F h ξ history (jstep+1)).1
    let s := sampleLength (1/16) g₁ g₂
    let R := (heatLaw Pbase 1).prod (stdGaussian X)
    klDiv Λ R≠⊤ →
    let β := precisionGain w
    let v := full β (retained p C.H (fun _=>⟨1,by norm_num⟩) s)
    let R₀ := lift (d:=d) (basis (0:Fin (n₀+1)))
    let μw := rawLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ w
    let S := (heatLaw Pbase (1-((1/2:ℝ)*s)^2)).prod (stdGaussian X)
    let law := impulseLaw C h ξ history jstep time g₁ g₂
    klDiv law S≠⊤ ∧
      (klDiv law S).toReal-(klDiv Λ R).toReal ≤
      (∫ z,j Pbase R₀ (chartT F C.p1 R₀) (1/2) z ∂μw)+∑ u : N p h,
        ∫ x,∫ y,logAt C (root C u) (addr C hH u) 1 (x,y)
          ∂(sourceRetainedJoint (Λ.condKernel x) (axis β v) β).fst ∂Λ.fst := by
  intro F Pbase p nw H n₀ ζ Λ s R hKL β v R₀ μw S law
  classical
  let : IsProbabilityMeasure Pbase := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F h ξ history (jstep+1)).1
  have hA : 90≤C.A := by have := C.hA; omega
  have ⟨hFin,hBound⟩ := VisitImpulseNativeExactProjection.actual hA C.k16 rfl C.cut
    C.hk C.hU C.hsc C.hlip C.x₀ C.hmode h hd ξ history jstep time g₁ g₂ Pbase hKL
  refine ⟨hFin,hBound.trans_eq ?_⟩
  let m := M p h
  let eqn : n₀+1=m := congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
  let μ₁ := reindex eqn (inputLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ)
  let J := lift (d:=d) (basis (slot (p:=p) (h:=h) none))
  let G := rootDefect F Pbase J
  let B := fun u : N p h=>rawDefect F g₁ g₂ 1 u
  obtain ⟨_,_,_,jRoot,_,_,_,_,hRoot,_,hLocal,hRI,_,_,_,_⟩ :=
    VisitImpulseNativeEntropySplitWitness.actual hA C.k16 rfl C.cut
      C.hk C.hU C.hsc C.hlip C.x₀ C.hmode h hd ξ history jstep time g₁ g₂ Pbase hKL
  have hiB (u : N p h) : Integrable (B u) μ₁ := hLocal u
  have hiG : Integrable G μ₁ := hRI.congr (ae_of_all _ (fun z=>hRoot z))
  have hh (u : N p h) : (∫ z,B u z ∂μ₁)=
      ∫ x,∫ y,logAt C (root C u) (addr C hH u) 1 (x,y)
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis β v) β).fst ∂Λ.fst :=
    VisitImpulseNativeStaticNodeFiniteMean.actual C hH ξ history jstep time g₁ g₂ w hw u
  have hG : (∫ z,G z ∂μ₁)=∫ z,j Pbase R₀ (chartT F C.p1 R₀) (1/2) z ∂μw :=
    VisitImpulseNativeStaticRootFiniteMean.actual (h:=h) C ξ history jstep time g₁ g₂ w hw
  change (∫ z,(∑ u,B u z)+G z ∂μ₁)=_
  rw [integral_add (integrable_finsetSum _ (fun u _=>hiB u)) hiG,
    integral_finsetSum _ (fun u _=>hiB u),add_comm]
  exact congrArg₂ (·+·) hG (Finset.sum_congr rfl (fun u _=>hh u))

end
end ColdStartV13.VisitImpulseNativeExactClockTerms
#print axioms ColdStartV13.VisitImpulseNativeExactClockTerms.actual
