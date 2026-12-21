import ColdStartV13.VisitMeanForcePressureGeometry
import ColdStartV13.VisitMeanForcePaidHeatLeaf
import ColdStartV13.VisitMeanForceUnitCenterLaw

namespace ColdStartV13.VisitMeanForcePhysicalPaidLeaf
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center center_cont)
open ColdStartV13.VisitMeanForceZeroGainReferenceLaws (reference radius_open)
open ColdStartV13.VisitMeanForceUnitActiveLaw (unitActive)
open ColdStartV13.VisitMeanForceUnitCenterLaw (centerActive centerActive_cont)
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.HeatEquation ColdStartV13.HeatFlowVelocity
open ColdStartV13.HeatTail ColdStartV13.ScoreAlgebra
open scoped ENNReal
noncomputable section

variable {d : ℕ}
local notation "X" => Space d

def unitSlope (C : Data d) (ζ : Reduction C.p C.H) (μ : Measure X)
    (i : Root C.p) (l : List (Clock C.p)) (x : X) (S : ℝ) : X :=
  ∫ y,C.frame.force (radius C.q i.val l) (centerActive C.frame i l x y)
      ∂unitActive μ (retained C.p C.H ζ S)

/-- A verified actual plan, with the live raw law and the literal
λ_i reference, bounds the heat gap of the actual unit-precision
conditional slope. Every term of the comparison uses the original
physical center and the same established phase-conditioned law. -/
theorem actual (C : Data d) (ζ : Reduction C.p C.H) (μ : Measure X) [IsProbabilityMeasure μ]
    (i : Root C.p) (l : List (Clock C.p)) (x : X)
    {S prec ξ : ℝ} (hS : S∈Icc (0:ℝ) (1/16)) (hp : 10≤prec) (hξ : 0<ξ) (hξ₁ : ξ≤1/2)
    (J : Measure (ArraySpace (Total C.p C.H+1) d × X)) [IsProbabilityMeasure J]
    (h₀ : J.fst=rawLaw μ (gain prec) (full (gain prec) (retained C.p C.H ζ S)))
    (h₁ : J.snd=reference C i l x) (B : ℝ≥0∞)
    (hB : let f := C.frame.force (radius C.q i.val l)
      (∫⁻u, ENNReal.ofReal (‖ξ • center C.frame x i.val l u.1+f (center C.frame x i.val l u.1)-
        ξ • u.2-f u.2‖^2) ∂J)≤B) :
    let P := heatPotential (prior C) 1
    ENNReal.ofReal (ξ*forceGap P x (gradient P x) (unitSlope C ζ μ i l x S) ξ)≤B := by
  intro P
  let r := radius C.q i.val l
  let s := r^2
  let v := 1-s
  let V := heatPotential (prior C) s
  let β := gain prec
  let η := retained C.p C.H ζ S
  let Y := ArraySpace (Total C.p C.H+1) d
  let F : Y→X := center (H:=C.H) C.frame x i.val l
  let g := C.frame.force r
  have hr := radius_open C i l
  have hR : 0<s := sq_pos_of_pos hr.1
  have hv : 0<v := by
    have h := mul_pos (sub_pos.mpr hr.2) (add_pos one_pos hr.1)
    unfold v s
    nlinarith only [h]
  have hwin : 2*ξ*v≤1 := by
    have hv₁ : v≤1 := sub_le_self _ hR.le
    calc
      2*ξ*v≤1*v := mul_le_mul_of_nonneg_right (by linarith) hv.le
      _≤1 := by simpa only [one_mul] using hv₁
  obtain ⟨hm,hVC,hSC,hLip,hForce⟩ := VisitMeanForcePressureGeometry.curved C hr.1 hr.2.le
  change g=gradient V at hForce
  have hF : Measurable F := (center_cont (H:=C.H) C.frame x i.val l).measurable
  have hg : Measurable g := by
    rw [hForce]
    exact ((toDual ℝ X).symm.toContinuousLinearEquiv.continuous.comp
      (hVC.fderiv_right (m:=1) (by norm_num)).continuous).measurable
  have href : J.map (Prod.snd : Y×X→X)=posterior (heatLaw (prior C) s) v x := h₁
  have hCenter := VisitMeanForceUnitCenterLaw.actual C.p1 ζ μ C.frame i l x hS hp
  change (rawLaw μ β (full β η)).map F=(unitActive μ η).map (centerActive C.frame i l x)
      at hCenter
  have hMean : (∫ u:Y×X,gradient V (F u.1) ∂J)=unitSlope C ζ μ i l x S := by
    rw [←hForce]
    have hFC : Measurable (centerActive (H:=C.H) C.frame i l x) :=
      (centerActive_cont C.frame i l x).measurable
    have hm : J.map (F ∘ Prod.fst)=(unitActive μ η).map (centerActive C.frame i l x) := by
      rw [←Measure.map_map hF measurable_fst,←Measure.fst,h₀]
      exact hCenter
    change (∫ u:Y×X,g ((F ∘ Prod.fst) u) ∂J)=_
    rw [←integral_map (hF.comp measurable_fst).aemeasurable hg.aestronglyMeasurable,hm,
      integral_map hFC.aemeasurable hg.aestronglyMeasurable]
    rfl
  change (∫⁻u:Y×X, ENNReal.ofReal (‖ξ • F u.1+g (F u.1)-ξ • u.2-g u.2‖^2) ∂J)≤B at hB
  rw [hForce] at hB
  have h := VisitMeanForcePaidHeatLeaf.actual (prior C) hR hv hξ hwin x Prod.snd
    (F ∘ Prod.fst) measurable_snd (hF.comp measurable_fst) hm hSC hLip href B hB
  change ENNReal.ofReal (ξ*forceGap (heatPotential (prior C) (s+v)) x
    (gradient (heatPotential (prior C) (s+v)) x) (∫u:Y×X,gradient V (F u.1) ∂J) ξ)≤B at h
  rw [hMean,show s+v=1 by unfold v;ring] at h
  exact h

#print axioms actual
end
end ColdStartV13.VisitMeanForcePhysicalPaidLeaf
