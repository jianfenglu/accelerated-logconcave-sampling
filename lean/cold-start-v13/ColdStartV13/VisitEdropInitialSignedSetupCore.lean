import ColdStartV13.VisitInitialPhysicalFields
import ColdStartV13.VisitInitialRawMarkDerivative
import ColdStartV13.VisitActualMovingChartControls
import ColdStartV13.VisitEulerianDensityPair
import ColdStartV13.VisitEdropInitialConditionalMarks
import ColdStartV13.VisitInitialSignedPairFTC
import ColdStartV13.VisitActualNativeMomentumEnergy
import ColdStartV13.VisitEdropInitialRootGeometry
import ColdStartV13.VisitInitialReferencePDE
import ColdStartV13.VisitLiteralTimeVelocity
import ColdStartV13.VisitFiniteSparePair
import ColdStartV13.VisitTerminalAllLabels
import ColdStartV13.VisitActualCurvePositive
import ColdStartV13.ClockScheduledHstarPrice

namespace ColdStartV13.VisitEdropInitialSignedSetup
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialSignedPairFTC
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialCanonicalTail
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitInitialRawMarkDerivative ColdStartV13.VisitRawLogPrice
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.GibbsCurvature ColdStartV13.RelativeDeBruijn ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitInitialPhysicalFields
open ColdStartV13.VisitActualCurvePositive ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitRelativePairAdjoint
open ColdStartV13.VisitEulerianDensityPair ColdStartV13.VisitFiniteSparePair
open ColdStartV13.VisitLiteralTimeVelocity
open scoped RealInnerProductSpace
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- Only the literal originally supplied physical inputs. The padded
dimension, source, pure root chart and phase are computed from them. -/
structure Setup (d h : ℕ) where
  C : ClockScheduledHstarPrice.Data d
  depth : ℕ
  ξ : ℝ
  history : ℕ→ℝ×ℝ
  jstep : ℕ
  time : ℕ
  g₁ : ℝ
  g₂ : ℝ
  w : ℝ

namespace Setup

variable (q : Setup d h)

def nw : ℕ := VisitTerminalAllLabels.size q.C.p h
def n : ℕ := (paddedRows q.C.p (h+1) q.nw q.g₁ q.g₂).length
abbrev M := State d (q.n+1)
def phase : Measure (X×X) := phaseLaw q.C.frame q.depth q.ξ q.history (q.jstep+1)
instance phase_probability : IsProbabilityMeasure q.phase :=
  (phaseLaw_hasMoment q.C.frame q.depth q.ξ q.history (q.jstep+1)).1
def ζ : Fin q.n→ℝ := fun _=>1
def a : Fin q.n→ℝ := paddedCoeff q.C.p (h+1) q.nw q.g₁ q.g₂
def b₀ : Fin (q.n+1)→ℝ :=
  observedColumn (spareCompletion (reduced q.a q.ζ)) (Fin.last q.n) (precisionGain q.w)
def b : Fin (q.n+1)→ℝ :=
  observedColumn (spareCompletion q.a) (Fin.last q.n) (precisionGain q.w)
def law : Measure q.M := rawLaw q.C.frame q.depth q.ξ q.history q.jstep
  (h+1) q.nw q.time q.g₁ q.g₂ (VisitTerminalAllLabels.paths q.C.p h) q.ζ q.w
def root : X→L[ℝ]ArraySpace (q.n+1) d := lift (basis (0:Fin (q.n+1)))
def chart : ℝ×q.M→q.M := chartT q.C.frame q.C.p1 q.root
def ref : Measure X := gibbs (scaledPotential q.C.U q.C.a)
def length : ℝ := sampleLength (1/16) q.g₁ q.g₂
def coeff : ℝ := VisitFiniteSparePair.coeff q.a q.ζ q.w

def good (k : Joint X→ℝ) : Prop :=
  (momentumObservedLaw q.phase (precisionGain q.w) (√(1-(precisionGain q.w)^2))).map (WithLp.toLp 2)=
    densityLaw (stdGaussian (Joint X)) k

def gauge (f : q.M→ℝ) (e : ℝ→q.M≃q.M) : ℝ :=
  let L := fun y : ℝ×q.M=>Real.log (VisitChartContinuity.obs (e y.1) f y.2)-Real.log (rdens q.ref q.root y.1 y.2)
  let B₀ := fun r=>initVel (logDensity q.ref (1-r^2)) q.root r
  let V := fun r y=>adv q.chart (e r) r y-B₀ r y
  let D := fun r=>∫ y,∑ i : Fin d,post (rdens q.ref q.root r) (slice L r) (B₀ r) (V r)
    (Xdir q.n i) 0 (q.coeff • Sdir q.n i) 0 y ∂q.law.map (fun y=>q.chart (r,y))
  q.length*(∫ r in (0:ℝ)..(1/2),(initialCDF q.C.p r-r)*D r)

def force (k : Joint X→ℝ) (t : ℝ) : ℝ :=
  ∫ y : q.M,inner ℝ (rawZ k q.w q.b₀ y) (Fout q.C.frame t y.1 (q.root.adjoint y.2)) ∂q.law

def trace (t : ℝ) : ℝ :=
  ∫ y : q.M,VisitInitialPhysicalPrefix.contraction (sourceQ q.phase q.w (rawRead q.b₀ y)) (canonicalRootK
    (fderiv ℝ (B q.C.frame t y.1) (q.root.adjoint y.2)-1)
    (fderiv ℝ (fun x=>B q.C.frame t x (q.root.adjoint y.2)) y.1)) ∂q.law

def leading (k : Joint X→ℝ) : ℝ :=
  q.length*signedFejer q.C.p (q.force k)+q.length^2*signedFejer q.C.p q.trace

structure Witness (e : ℝ→q.M≃q.M) (f : q.M→ℝ) (k : Joint X→ℝ) : Prop where
  ratios : RatioTwo f
  density : q.law=densityLaw (vol d (q.n+1)) f
  exact_raw : q.law=densityLaw (vol d (q.n+1)) (raw k q.b₀)
  smooth : ContDiff ℝ 2 k
  pos : ∀y,0<k y
  chart : ∀t∈IntTime,∀y,e t y=q.chart (t,y)
  signed : q.gauge f e=q.leading k

def canonical (q : Setup d h) (k : Joint (Space d)→ℝ) : Prop :=
  ∀ᵐ y ∂q.law,rawZ k q.w q.b y=VisitEdropInitialConditionalMarks.sourceZ q.phase q.w (rawRead q.b y)

theorem same_column (q : Setup d h) : q.b₀=q.b := by
  have he : reduced q.a q.ζ=q.a := by
    funext i
    exact one_mul (q.a i)
  unfold b₀ b
  rw [he]

end Setup
end
end ColdStartV13.VisitEdropInitialSignedSetup
#print axioms ColdStartV13.VisitEdropInitialSignedSetup.Setup.same_column
