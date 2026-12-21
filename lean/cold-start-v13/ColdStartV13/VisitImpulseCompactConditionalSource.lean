import ColdStartV13.VisitImpulseCompactColumn
import ColdStartV13.VisitActualMixedGainTape

namespace ColdStartV13.VisitImpulseCompactConditionalSource
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitActualTraceSlots ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitImpulseKeepLaw
open ColdStartV13.VisitImpulseTreeRestriction ColdStartV13.VisitImpulseCompactColumn
open ColdStartV13.VisitImpulseCompactPhysicalCoeff
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
local notation "Tn" => ClockScheduledRetainedColumn.size
local notation "Wn" => VisitTerminalAllLabels.size
variable {p h d : ℕ}
local notation "X" => Space d

/-- Exactly the compact finite-precision conditional source used in
the impulse analysis: same β, normalized read, spare, physical
coefficients and conditional momentum prior as the padded price. -/
theorem actual (hp : 1≤p) (μ : Measure X) [IsProbabilityMeasure μ]
    (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) :
    let len := sampleLength (1/16) g₁ g₂
    let ζ := ones (p:=p) (h:=h)
    let β := precisionGain w
    let eqn := paddedRows_length p (h+1) (Wn p h) g₁ g₂
    let η : Fin (physicalCount p h+Wn p h)→ℝ :=
      fun j=>paddedCoeff p (h+1) (Wn p h) g₁ g₂ (j.cast eqn.symm)
    let b := observedColumn (spareCompletion η) (Fin.last _) β
    let e := full β (retained p (h+1) ζ len)
    ((sourceRetainedJoint μ (axis β e) β).fst).map (keep (select (p:=p) (h:=h)))=
      (sourceRetainedJoint μ (lift b) β).fst := by
  intro len ζ β eqn η b e
  have hb : 0<β := (precisionGain_bounds hw).1
  have hβ : β^2<1 := by
    change (Real.sqrt (w/(1+w)))^2<1
    have hw₀ : 0≤w/(1+w) := div_nonneg (by linarith) (by linarith)
    rw [Real.sq_sqrt hw₀,div_lt_one (by linarith)]
    linarith
  have hs : 0≤len ∧ len≤1/16 := (VisitGaussianDirection.sampleLength_small g₁ g₂)
  have hMs : mass (retained p (h+1) ζ len)≤1/128 := by
    apply (retained_mass hp ζ len).trans
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2]
  have hMβ : mass (retained p (h+1) ζ len)≤β^2 :=
    hMs.trans ((by norm_num : (1:ℝ)/128≤10/11).trans (precisionGain_bounds hw).2.1)
  have he : ∑ i,(e i)^2=β^2 := fixed_norm _ _ hMβ
  have hηe : physicalCoeffs ζ len=η := physical_literal (p:=p) (h:=h) g₁ g₂
  have hη : mass η<1 := by rw [←hηe,physical_mass]; linarith
  have hAxis : axis (d:=d) β (e ∘ select)=lift b := by
    unfold axis
    rw [show e ∘ select=full β η from (same_column ζ len β).trans (congrArg (full β) hηe)]
    congr 1
    funext j
    have hj := congrFun (observed_full η hη hb) j
    change full β η j/β=b j
    rw [←hj]
    exact mul_div_cancel_left₀ _ hb.ne'
  rw [finite_keep μ select e (coeff_support ζ len β) hb hβ he,hAxis]

end
end ColdStartV13.VisitImpulseCompactConditionalSource
#print axioms ColdStartV13.VisitImpulseCompactConditionalSource.actual

