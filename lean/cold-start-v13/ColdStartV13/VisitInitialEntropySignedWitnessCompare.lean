import ColdStartV13.VisitEdropInitialLengthTransport
import ColdStartV13.VisitInitialEntropyPhaseUnique
import ColdStartV13.VisitActualCurvePositive
import ColdStartV13.VisitInitialSignedPairFTC
import ColdStartV13.VisitActualMovingChartControls
import ColdStartV13.VisitInitialReferencePDE
import ColdStartV13.VisitEulerianDensityPair
import ColdStartV13.VisitFiniteSparePair
import ColdStartV13.VisitInitialEntropyMaterial
import ColdStartV13.VisitTerminalAllLabels

namespace ColdStartV13.VisitInitialEntropySignedWitnessCompare
open Set Filter MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitInitialEntropyRawLikelihood ColdStartV13.VisitInitialEntropyInitialSignedAverage
open ColdStartV13.VisitInitialSignedPairFTC ColdStartV13.VisitActualMovingChartControls
open ColdStartV13.VisitActualCurvePositive
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitEulerianDensityPair
open ColdStartV13.VisitFiniteSparePair
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitGaussianSupply ColdStartV13.OuterTableColumns ColdStartV13.VisitPrecisionAverage
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn
noncomputable section

variable {d n h : ℕ}
local notation "X" => Space d
local notation "M" => State d (n+1)
local notation "Wn" => VisitTerminalAllLabels.size

/-- The actual manuscript's signed C* expression. The position and spare
score operate at one fixed physical time; only the known chart T is
differentiated in time. -/
def signedQ (m : ℕ) (μ : Measure M) (P : Measure X) (R : X→L[ℝ]ArraySpace (n+1) d)
    (T : ℝ×M→M) (α sl : ℝ) (b : Fin (n+1)→ℝ) (k : Joint X→ℝ) (e : ℝ→M≃M) : ℝ :=
  let L := fun y : ℝ×M=>Real.log (obs (e y.1) (raw k b) y.2)-Real.log (rdens P R y.1 y.2)
  let B := fun r=>initVel (logDensity P (1-r^2)) R r
  let V := fun r y=>adv T (e r) r y-B r y
  let D := fun r=>∫ y,∑ i : Fin d,post (rdens P R r) (slice L r) (B r) (V r)
    (Xdir n i) 0 (α • Sdir n i) 0 y ∂μ.map (fun y=>T (r,y))
  sl*(∫ r in (0:ℝ)..(1/2),(initialCDF m r-r)*D r)

theorem same (m : ℕ) (μ : Measure M) (P : Measure X) (R : X→L[ℝ]ArraySpace (n+1) d)
    (T : ℝ×M→M) (α sl : ℝ) (b : Fin (n+1)→ℝ)
    (k₁ k₂ : Joint X→ℝ) (hk₁ : Continuous k₁) (hk₂ : Continuous k₂)
    (hp₁ : ∀y,0≤k₁ y) (hp₂ : ∀y,0≤k₂ y)
    (hK : densityLaw (stdGaussian (Joint X)) k₁=densityLaw (stdGaussian (Joint X)) k₂)
    (e₁ e₂ : ℝ→M≃M)
    (he₁ : ∀t∈IntTime,∀y,e₁ t y=T (t,y)) (he₂ : ∀t∈IntTime,∀y,e₂ t y=T (t,y)) :
    signedQ m μ P R T α sl b k₁ e₁=signedQ m μ P R T α sl b k₂ e₂ := by
  have hk := phase_unique k₁ k₂ hk₁ hk₂ hp₁ hp₂ hK
  subst k₂
  unfold signedQ
  dsimp only
  apply congrArg (fun x : ℝ=>sl*x)
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ)≤1/2)
  intro t ht
  have he : e₁ t=e₂ t := by
    apply Equiv.ext
    intro y
    exact (he₁ t ht y).trans (he₂ t ht y).symm
  have hL :
      slice (fun y : ℝ×M=>Real.log (obs (e₁ y.1) (raw k₁ b) y.2)-Real.log (rdens P R y.1 y.2)) t=
        slice (fun y : ℝ×M=>Real.log (obs (e₂ y.1) (raw k₁ b) y.2)-Real.log (rdens P R y.1 y.2)) t := by
    funext y
    change Real.log (obs (e₁ t) (raw k₁ b) y)-Real.log (rdens P R t y)=
      Real.log (obs (e₂ t) (raw k₁ b) y)-Real.log (rdens P R t y)
    rw [he]
  dsimp only
  rw [hL,he]

/-- Compare the specific clipped choice in the outer initial bound to
any second physical choice at the manuscript's live precision. The
native chart and raw law remain literally the same on the bracket. -/
theorem actual (C : Data d) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep step time : ℕ) (k₁ k₂ : ℝ→Joint X→ℝ)
    (hk₁ : ∀w≥10,Continuous (k₁ w) ∧ (∀y,0≤k₁ w y) ∧
      (momentumObservedLaw (phaseLaw C.frame depth ξ history (jstep+1))
        (precisionGain w) (√(1-(precisionGain w)^2))).map (WithLp.toLp 2)=
          densityLaw (stdGaussian (Joint X)) (k₁ w))
    (hk₂ : ∀w≥10,Continuous (k₂ w) ∧ (∀y,0≤k₂ w y) ∧
      (momentumObservedLaw (phaseLaw C.frame depth ξ history (jstep+1))
        (precisionGain w) (√(1-(precisionGain w)^2))).map (WithLp.toLp 2)=
          densityLaw (stdGaussian (Joint X)) (k₂ w)) :
    let g₁ := fun o : Realization d=>readScalar o step 0
    let g₂ := fun o : Realization d=>readScalar o step 1
    let n := fun o=>(paddedRows C.p (h+1) (Wn C.p h) (g₁ o) (g₂ o)).length
    let E := fun o=>State d (n o+1)
    let a := fun o=>paddedCoeff C.p (h+1) (Wn C.p h) (g₁ o) (g₂ o)
    let ζ := fun o (_ : Fin (n o))=>(1:ℝ)
    let b := fun o w=>observedColumn (spareCompletion (a o)) (Fin.last (n o)) (precisionGain w)
    let R := fun o=>lift (d:=d) (basis (0:Fin (n o+1)))
    let T := fun o=>chartT C.frame C.p1 (R o)
    let P := gibbs (scaledPotential C.U C.a)
    let μ := fun o w=>rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time
      (g₁ o) (g₂ o) (paths C.p h) (ζ o) w
    let sl := fun o=>sampleLength (1/16) (g₁ o) (g₂ o)
    ∀ e₁ e₂ : (o : Realization d)→ℝ→ℝ→E o≃E o,
      (∀o w,∀t∈IntTime,∀y,e₁ o w t y=T o (t,y)) →
      (∀o w, w∈Ioc (10:ℝ) (endPoint (C.L:ℝ)) → ∀t∈IntTime,∀y,e₂ o w t y=T o (t,y)) →
      let Q := fun (k : ℝ→Joint X→ℝ) (e : (o : Realization d)→ℝ→ℝ→E o≃E o) o w p=>signedQ C.p (μ o p) P (R o) (T o) (coeff (a o) (ζ o) p)
        (sl o) (b o p) (k p) (e o w)
      (∀ᵐ o ∂baseMeasure d,∀ᵐ w ∂bracketMeasure C.L,
        Q k₁ e₁ o w (clip C w)=Q k₂ e₂ o w (max 10 w)) ∧
      (∫ o,∫ w,Q k₁ e₁ o w (clip C w) ∂bracketMeasure C.L ∂baseMeasure d)=
        ∫ o,∫ w,Q k₂ e₂ o w (max 10 w) ∂bracketMeasure C.L ∂baseMeasure d := by
  intro g₁ g₂ n E a ζ b R T P μ sl e₁ e₂ he₁ he₂ Q
  have hEq (o : Realization d) : ∀ᵐ w ∂bracketMeasure C.L,Q k₁ e₁ o w (clip C w)=Q k₂ e₂ o w (max 10 w) := by
    filter_upwards [VisitActualCurvePositive.bracket_support (C.L:ℝ)] with w hw
    have hclip : clip C w=max 10 w := congrArg (max 10) (min_eq_left hw.2)
    rw [hclip]
    let p := max 10 w
    obtain ⟨hk₁',hp₁,hK₁⟩ := hk₁ p (le_max_left _ _)
    obtain ⟨hk₂',hp₂,hK₂⟩ := hk₂ p (le_max_left _ _)
    exact same C.p (μ o p) P (R o) (T o) (coeff (a o) (ζ o) p) (sl o) (b o p)
      (k₁ p) (k₂ p) hk₁' hk₂' hp₁ hp₂ (hK₁.symm.trans hK₂)
      (e₁ o w) (e₂ o w) (he₁ o w) (he₂ o w hw)
  exact ⟨ae_of_all _ hEq,integral_congr_ae (ae_of_all _ (fun o=>integral_congr_ae (hEq o)))⟩

#print axioms same
#print axioms actual
end
end ColdStartV13.VisitInitialEntropySignedWitnessCompare
