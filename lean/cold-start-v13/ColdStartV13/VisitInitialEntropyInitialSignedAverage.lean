import ColdStartV13.VisitInitialEntropyInitialSigned
import ColdStartV13.VisitInitialEntropyJointAverage
import ColdStartV13.VisitEdropInitialLengthTransport

namespace ColdStartV13.VisitInitialEntropyInitialSignedAverage
open Set Filter MeasureTheory ProbabilityTheory InformationTheory WithLp ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledHstarPrice.Data
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitInitialSignedPairFTC
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitActualMovingChartControls
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitInitialEntropyJointRaw ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitInitialEntropySelectedBounds ColdStartV13.VisitInitialEntropyJointAverage
open ColdStartV13.VisitInitialEntropyInitialSigned ColdStartV13.VisitMixedBracketAverage
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitInitialPhysicalFields
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitEulerianDensityPair
open ColdStartV13.VisitFiniteSparePair
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitTerminalPhaseBudget ColdStartV13.OuterTableColumns
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn
open scoped ENNReal
noncomputable section

variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

/-- Original sampled initial entropy endpoint equals the signed native
C* contribution up to the actually priced initial remainder, integrated
over the original sampled Gaussian length and finite precision bracket.
The result retains the exact live phase and physical root chart. It
does not replace the signed C* contribution by a norm or erase it. -/
theorem manuscript : ∃Amin:ℕ,∀{d h:ℕ} (C : Data d) (_hA : Amin≤C.A) (_hH : h+1=C.H)
    (_i : Root C.p) (_a : Prefix C.p C.H) (_u : C.ClockChoice)
    (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep step time : ℕ)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞),
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    let Budget := C.maximum step Λ+Ipos+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*excess Λ ν+
      ENNReal.ofReal (Precision.ε₀ C.A C.k)^2
    let g₁ := fun o : Realization d=>readScalar o step 0
    let g₂ := fun o : Realization d=>readScalar o step 1
    let n := fun o=> (paddedRows C.p (h+1) (Wn C.p h) (g₁ o) (g₂ o)).length
    let M := fun o=>State d (n o+1)
    let R := fun o=>lift (d:=d) (basis (0:Fin (n o+1)))
    let a := fun o=>paddedCoeff C.p (h+1) (Wn C.p h) (g₁ o) (g₂ o)
    let ζ := fun o (_ : Fin (n o))=>(1:ℝ)
    let b := fun o w=>observedColumn (spareCompletion (a o)) (Fin.last (n o)) (precisionGain (clip C w))
    let μ := fun o w=>rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time
      (g₁ o) (g₂ o) (paths C.p h) (ζ o) (clip C w)
    let sl := fun o=>sampleLength (1/16) (g₁ o) (g₂ o)
    let T := fun o=>chartT C.frame C.p1 (R o)
    let P := gibbs (scaledPotential C.U C.a)
    ∃ k : ℝ→Joint (Space d)→ℝ,
      (∀w≥10,ContDiff ℝ 2 (k w) ∧ (∀y,0<k w y) ∧
        (momentumObservedLaw Λ (precisionGain w) (√(1-(precisionGain w)^2))).map (WithLp.toLp 2)=
          densityLaw (stdGaussian (Joint (Space d))) (k w)) ∧
      ∃ e : ∀(o : Realization d), ℝ→ℝ→M o≃M o,
        (∀o w t,t∈IntTime→∀y,e o w t y=T o (t,y)) ∧
        let A := fun o w=>∫ y,j P (R o) (T o) (1/2) y ∂μ o w
        let L := fun o w (y : ℝ×M o)=>Real.log (obs (e o w y.1) (raw (k (clip C w)) (b o w)) y.2)-
          Real.log (rdens P (R o) y.1 y.2)
        let B := fun o r=>initVel (logDensity P (1-r^2)) (R o) r
        let V := fun o w r y=>adv (T o) (e o w r) r y-B o r y
        let D := fun o w r=>∫ y,∑ i : Fin d,post (rdens P (R o) r) (slice (L o w) r) (B o r) (V o w r)
          (Xdir (n o) i) 0 (coeff (a o) (ζ o) (clip C w) • Sdir (n o) i) 0 y
          ∂(μ o w).map (fun y=>T o (r,y))
        let Q := fun o w=>sl o*(∫ r in (0:ℝ)..(1/2),(initialCDF C.p r-r)*D o w r)
        (∫⁻ o,∫⁻ w,ENNReal.ofReal |A o w-Q o w| ∂bracketMeasure C.L ∂baseMeasure d)≤
          ENNReal.ofReal (1/2:ℝ)*(ENNReal.ofReal C.a*
            (1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*pricePolynomial C.q⁻¹)*Budget) +
            ENNReal.ofReal (Real.sqrt C.a)*Budget := by
  obtain ⟨Amin,hAmin⟩ := VisitInitialEntropyJointAverage.manuscript
  refine ⟨Amin,?_⟩
  intro d h C hA hH i a₀ u depth ξ hξ history jstep step time ν _ Ipos Λ hKL Budget g₁ g₂ n M R a ζ b μ sl T P
  classical
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  obtain ⟨k,hk,hLag⟩ := hAmin (h:=h) C hA hH i a₀ u depth hξ history jstep step time ν Ipos hKL
  refine ⟨k,hk,?_⟩
  let W (o : Realization d) (w : ℝ) := VisitInitialEntropyInitialSigned.actual (h:=h) C depth hξ history jstep time
    (g₁ o) (g₂ o) (clip_bounds C w).1 (clip_bounds C w).2 (k (clip C w))
    (hk _ (clip_bounds C w).1).1 (hk _ (clip_bounds C w).1).2.1 (hk _ (clip_bounds C w).1).2.2
  let e (o : Realization d) (w : ℝ) : ℝ→M o≃M o := Classical.choose (W o w)
  refine ⟨e,fun o w t ht=>((Classical.choose_spec (W o w)).1 t ht),?_⟩
  intro A L B V D Q
  let G := fun o w=>∫⁻ t in Ioc (0:ℝ) (1/2),literalRawLag (h:=h) C t depth ξ history jstep step time
    k o (max 10 w) ∂volume
  let E := ENNReal.ofReal (Real.sqrt C.a)*Budget
  let νw := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure νw := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hFloor : ENNReal.ofReal (Precision.ε₀ C.A C.k)^2≤Budget := by
    unfold Budget
    exact le_add_of_nonneg_left (by positivity)
  have hS (o : Realization d) (w : ℝ) (hW : clip C w=max 10 w) :
      ENNReal.ofReal |A o w-Q o w|≤G o w+E := by
    have hClock : ENNReal.ofReal |A o w-Q o w|≤
        (∫⁻ t in Ioc (0:ℝ) (1/2),literalRawLag (h:=h) C t depth ξ history jstep step time k o (clip C w) ∂volume)+
          ENNReal.ofReal ((sl o)^2*(Precision.ε₀ C.A C.k)^4) := (Classical.choose_spec (W o w)).2
    have hG : (∫⁻ t in Ioc (0:ℝ) (1/2),literalRawLag (h:=h) C t depth ξ history jstep step time k o (clip C w) ∂volume)=G o w :=
      congrArg (fun p : ℝ=>∫⁻ t in Ioc (0:ℝ) (1/2),literalRawLag (h:=h) C t depth ξ history jstep step time k o p ∂volume) hW
    rw [hG] at hClock
    exact hClock.trans (add_le_add_right (VisitInitialEntropySelectedBounds.remainder C (g₁ o) (g₂ o) Budget hFloor) _)
  have hSupp : ∀ᵐ w ∂νw,clip C w=max 10 w := by
    filter_upwards [VisitActualCurvePositive.bracket_support (C.L:ℝ)] with w hw
    exact congrArg (max 10) (min_eq_left hw.2)
  have hUpper (o : Realization d) :
      (∫⁻ w,ENNReal.ofReal |A o w-Q o w| ∂νw)≤(∫⁻ w,G o w ∂νw)+E := by
    calc
      _ ≤ ∫⁻ w,G o w+E ∂νw := lintegral_mono_ae (hSupp.mono (fun w hw=>hS o w hw))
      _ = _ := by
        rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  calc
    _ ≤ ∫⁻ o,(∫⁻ w,G o w ∂νw)+E ∂baseMeasure d := lintegral_mono hUpper
    _ = (∫⁻ o,∫⁻ w,G o w ∂νw ∂baseMeasure d)+E := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    _ ≤ _ := add_le_add_left hLag _

#print axioms clip_bounds
#print axioms manuscript
end
end ColdStartV13.VisitInitialEntropyInitialSignedAverage
