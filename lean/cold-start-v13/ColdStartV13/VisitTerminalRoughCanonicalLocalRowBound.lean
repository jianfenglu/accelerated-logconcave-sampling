import ColdStartV13.VisitTerminalRoughActualLocalRowBound
import ColdStartV13.VisitStackAuxiliaryBPActualLocalContinuityBundle

namespace ColdStartV13.VisitTerminalRoughCanonicalLocalRowBound
open Filter Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientLocalBarePoint (nativeBare)
open ColdStartV13.VisitCoefficientLocalEndpoint (localN)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitCoefficientLocalNativeLag
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M paths)
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitGaussianDirection (sampleLength_small)
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitStackAuxiliaryCompactColumn (reduceAt)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep spareCompletion)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitTerminalCalibratedDirect
open ColdStartV13.VisitTerminalActualUpperLaw
open ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitTerminalNativeTail
open ColdStartV13.VisitPrecisionAverage (endPoint)
open scoped ENNReal ContDiff ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1000000
variable {d h:ℕ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

/-- Literal original terminal zero-gain row: the quantitative bound and
actual-row measurability use one and the same selected likelihood and chart. -/
theorem actual (C:Data d) (H:C.H=h+1) (w:N C.p h) (u:C.ClockChoice)
    (depth:ℕ) (ξ:ℝ) (hist:ℕ→ℝ×ℝ) (step time:ℕ) (ν:Measure X) [IsProbabilityMeasure ν]
    (J:X→ℝ)(hJ:ContDiff ℝ 2 J) (ζ:Reduction C.p C.H)
    {t p:ℝ}(ht:t∈Icc (0:ℝ) (1/2))(hp:10≤p)(hm:p≤endPoint C.L+6)
    (g₁ g₂:ℝ)(θ:X→(X×X)≃ᵐ(X×X))
    (E:State d (M C.p h)≃State d (M C.p h))
    (hE:Continuous E) (hEinv:Continuous E.symm)
    (hs:∀x,peek (Fin.last (physicalCount C.p h+Wn C.p h)) (E x)=
      peek (Fin.last (physicalCount C.p h+Wn C.p h)) x)
    (hT:∀x v,E (x+atom (Fin.last (physicalCount C.p h+Wn C.p h)) v)=
      E x+atom (Fin.last (physicalCount C.p h+Wn C.p h)) v)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(hkP:∀x,0<k x) :
    let Λ:=phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let β:=precisionGain p
    let s:=sampleLength (1/16) g₁ g₂
    let ζh : Reduction C.p (h+1) := H ▸ ζ
    let m:=physicalCount C.p h+Wn C.p h
    let e:=paddedRows_length C.p (h+1) (Wn C.p h) g₁ g₂
    let R:=fun j=>reduceAt ζh (j.cast e)
    let η : Fin m→ℝ:=fun j=>reduced (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂) R (j.cast e.symm)
    let b:=observedColumn (spareCompletion η) (Fin.last m) β
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw C.frame depth ξ hist step (h+1) (Wn C.p h) time g₁ g₂ (paths C.p h) R)).map E
    let O:=hi (fun x:State d (m+1)=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last m)) η p
    let row:=VisitStackAuxiliaryBPActualRowView.localView C w g₁ g₂ E θ false (rel J k b)
    let K:=(klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal
    let a : Choice C := ⟨root C w,branch C H w,false⟩
    let hr:=ColdStartV13.ComparisonTableTree.radius_bounds C.frame.q_pos C.frame.q_ceil a.root.val (List.ofFn a.address.2)
    (momentumObservedLaw Λ β (Real.sqrt (1-β^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k →
    Matches C hr.1 hr.2 false (u a.root a.address) θ →
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ → 0≤K →
    gaussianLocal C u Λ a ζ s p .lag≤1 →
    Measurable row ∧
    (∫⁻ z,ENNReal.ofReal (‖row (O z)‖^2) ∂μ.prod (stdGaussian X))≤
      ENNReal.ofReal (2+4*(C.q⁻¹)^110*K) := by
  intro Λ β s ζh m e R η b μ O row K a hr hLaw hθ hKL hK hg
  have hHle : C.H ≤ C.k := Nat.div_le_self _ _
  have hh : h≤C.k := by omega
  have hcont : Continuous row :=
    VisitStackAuxiliaryBPActualLocalContinuous.actual C hh w g₁ g₂ E hEinv θ
      (u a.root a.address) J hJ k hk hkP b hθ
  refine ⟨hcont.measurable, ?_⟩
  exact VisitTerminalRoughActualLocalRowBound.actual C H w u false depth ξ
    hist step time ν J (hJ.of_le (by norm_num)) ζ ht hp hm g₁ g₂ θ E hE hs hT k hk hkP
    hLaw hθ hcont.measurable hKL hK hg
end
end ColdStartV13.VisitTerminalRoughCanonicalLocalRowBound
#print axioms ColdStartV13.VisitTerminalRoughCanonicalLocalRowBound.actual
