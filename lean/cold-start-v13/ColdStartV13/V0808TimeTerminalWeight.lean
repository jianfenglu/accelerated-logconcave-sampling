import ColdStartV13.V0808InitialHeldSampledJoin
import ColdStartV13.V0808InitialWeightedHighEndpoint
import ColdStartV13.V0808InitialHeldScheduledCEFace
import ColdStartV13.V0808TimeTerminalCompact

/-! Original high-precision rough estimate for the sum of the written
star cost and the weighted original Gram cost. Unlike the sharp-window
comparison, only a fixed-p conditional excess payment enters. -/
namespace ColdStartV13.V0808TimeTerminalWeight
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open scoped RealInnerProductSpace ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808InitialHEBWeightedRay (cost gram exact_base)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.V0808InitialNativeHessian (matrix)
open ColdStartV13.V0808InitialNativePrior (prior)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.V0808InitialHighNumeric (weight weight_nonneg)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHEBRootProduct (pricedRead zeroLocal)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.VisitSparePhysical (precisionGain observedColumn)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem point (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (x y z : X) :
    cost C t (x,(y,z))≤ENNReal.ofReal (weight C)*ENNReal.ofReal (‖z‖^2) := by
  let b := (12*priceC C.q)^2*C.a
  let m := 21*C.q⁻¹^2*C.a
  have h := ((V0808InitialNativeHessian.actual C ht (x+t • B C.frame t x y)).2.2 z).2
  have g := V0808InitialNativeInitialBank.cap C x y z
  have ha := C.pars.1.le
  have hb : 0≤b := mul_nonneg (sq_nonneg _) ha
  have hm : 0≤m := by unfold m; positivity
  have hb' : 0≤C.a*‖z‖^2 := mul_nonneg ha (sq_nonneg _)
  unfold cost
  rw [←exact_base C ht x y z]
  change ENNReal.ofReal _+ENNReal.ofReal b*ENNReal.ofReal (initialGram C.frame (prior C) (x,y) z z)≤_
  calc
    _ ≤ ENNReal.ofReal (C.a*‖z‖^2)+ENNReal.ofReal b*ENNReal.ofReal (m*‖z‖^2) :=
      add_le_add (ENNReal.ofReal_le_ofReal h) (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal g))
    _ = ENNReal.ofReal (weight C)*ENNReal.ofReal (‖z‖^2) := by
      rw [←ENNReal.ofReal_mul hb,←ENNReal.ofReal_add hb' (mul_nonneg hb (mul_nonneg hm (sq_nonneg _))),
        ←ENNReal.ofReal_mul (weight_nonneg C)]
      congr 1
      dsimp [weight,b,m]
      ring

set_option maxHeartbeats 1600000 in
theorem priced (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) (hpU : p≤endPoint D.C.L+6)
    :
    let Λ := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
    letI := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
    let s := sampleLength (1/16) D.g₁ D.g₂
    let ν := heatLaw D.reference 1
    pricedRead (grid:=D.C.p) D.C.H Λ s p (star D.C t)+
        ENNReal.ofReal ((12*priceC D.C.q)^2*D.C.a)*pricedRead (grid:=D.C.p) D.C.H Λ s p (gram D.C)
      ≤ENNReal.ofReal ((D.C.q⁻¹)^106)*Data.excess Λ ν := by
  intro Λ s ν
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  let : IsProbabilityMeasure D.reference := D.reference_probability
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw D.reference 1
  have hKL := V0808GainOldEntropy.actual D.C.frame D.depth hξ D.hist D.step D.reference
  let k := V0808OldBracketL1.likelihood D.C D.depth D.ξ D.hist D.step p
  have hk : ContDiff ℝ 2 k ∧ (∀y,0<k y) ∧
      (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k :=
    (V0808CanonicalOldLikelihood.actual D.C.frame D.depth hξ D.hist D.step).2 p hp
  -- Both pricedRead terms are invariant under this change of coordinates.
  -- Use the identity chart on the *same* old law, not a new distribution.
  let E : D.Ambient≃D.Ambient := Equiv.refl D.Ambient
  have hE : Continuous E := continuous_id
  have hEi : Continuous E.symm := continuous_id
  have hPaid := (V0808InitialHeldWeightedPrices.actual D.C D.depth hξ D.hist D.step
    D.H D.nw D.time D.g₁ D.g₂ D.paths hpaths ht hp k hk.1 hk.2.1 hk.2.2 E hE hEi).1
  let b := observedColumn (spareCompletion D.retainedColumn) D.spare (precisionGain p)
  let Z := momentum k (precisionGain p) ∘ (rawRead b ∘ E.symm)
  let R := fun y : D.Ambient=>((E.symm y).1,(readBlock (0:Fin (D.count+1)) (E.symm y).2,Z y))
  have hZ : (∫⁻ y,ENNReal.ofReal (‖Z y‖^2) ∂D.fullLaw E p) ≤ ENNReal.ofReal (3*p)*Data.excess Λ ν :=
    (V0808InitialMomentumOnChart.actual D.C.frame D.depth D.ξ D.hist D.step D.H D.nw D.time D.C.p1
      D.g₁ D.g₂ D.paths hpaths D.reduction (fun j=>(D.reduction_bounds j).1)
      (fun j=>(D.reduction_bounds j).2) ν hKL hp k hk.1 hk.2.1 hk.2.2 E hE hEi).2
  calc
    _ = ∫⁻ y,cost D.C t (R y) ∂D.fullLaw E p := hPaid.symm
    _ ≤ ∫⁻ y,ENNReal.ofReal (weight D.C)*ENNReal.ofReal (‖Z y‖^2) ∂D.fullLaw E p :=
      lintegral_mono (fun y=>point D.C ht _ _ _)
    _ = ENNReal.ofReal (weight D.C)*(∫⁻ y,ENNReal.ofReal (‖Z y‖^2) ∂D.fullLaw E p) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (weight D.C)*(ENNReal.ofReal (3*p)*Data.excess Λ ν) := mul_le_mul' le_rfl hZ
    _ ≤ _ := by
      rw [←mul_assoc,←ENNReal.ofReal_mul (weight_nonneg D.C)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (V0808InitialHighNumeric.actual D.C hpU)) le_rfl

end
end ColdStartV13.V0808TimeTerminalWeight
#assert_standard_axioms ColdStartV13.V0808TimeTerminalWeight.point
#assert_standard_axioms ColdStartV13.V0808TimeTerminalWeight.priced
