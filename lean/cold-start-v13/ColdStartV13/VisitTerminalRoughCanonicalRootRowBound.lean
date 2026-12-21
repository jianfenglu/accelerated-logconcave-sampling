import ColdStartV13.VisitTerminalRoughBPPullAtHeight
import ColdStartV13.VisitTerminalRoughBPRowPull
import ColdStartV13.VisitStackAuxiliaryBPActualRootOriginalBundle
import ColdStartV13.VisitStackAuxiliaryBPActualRootContinuous

namespace ColdStartV13.VisitTerminalRoughCanonicalRootRowBound
open Filter Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitCoefficientInitialNativeLag (Matches)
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

/-- The original root at t=c=1/2, on the same compact B_p observation.
Native row continuity and the true initial coefficient identities give the
finite p price without an extra measurability or conditional-law premise. -/
theorem actual (C:Data d) (H:C.H=h+1) (u:C.ClockChoice)
    (depth:ℕ) (ξ:ℝ) (hist:ℕ→ℝ×ℝ) (step time:ℕ) (ν:Measure X) [IsProbabilityMeasure ν]
    (J:X→ℝ)(hJ:ContDiff ℝ 2 J) (ζ:Reduction C.p C.H)
    {p:ℝ}(hp:10≤p)(hm:p≤endPoint C.L+6)
    (g₁ g₂:ℝ)(θ:X→X≃ᵐX) (hθ:Matches C (1/2) θ)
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
    let _s:=sampleLength (1/16) g₁ g₂
    let ζh : Reduction C.p (h+1) := H ▸ ζ
    let m:=physicalCount C.p h+Wn C.p h
    let e:=paddedRows_length C.p (h+1) (Wn C.p h) g₁ g₂
    let R:=fun j=>reduceAt ζh (j.cast e)
    let η : Fin m→ℝ:=fun j=>reduced (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂) R (j.cast e.symm)
    let b:=observedColumn (spareCompletion η) (Fin.last m) β
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw C.frame depth ξ hist step (h+1) (Wn C.p h) time g₁ g₂ (paths C.p h) R)).map E
    let O:=hi (fun x:State d (m+1)=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last m)) η p
    let row:=VisitStackAuxiliaryBPActualRootView.rootView C (1/2) E θ (rel J k b)
    let K:=(klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal
    (momentumObservedLaw Λ β (Real.sqrt (1-β^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k →
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ → 0≤K →
    gaussianInitialScore C (1/2) Λ≤1 →
    Measurable row ∧
    (∫⁻ z,ENNReal.ofReal (‖row (O z)‖^2) ∂μ.prod (stdGaussian X))≤
      ENNReal.ofReal (2+4*(C.q⁻¹)^110*K) := by
  intro Λ β s ζh m e R η b μ O row K hLaw hKL hK hg
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  have ht : (1/2:ℝ)∈Icc (0:ℝ) (1/2) := ⟨by norm_num,le_rfl⟩
  have hcont : Continuous row :=
    VisitStackAuxiliaryBPActualRootContinuous.actual C ht E hEinv θ hθ J hJ k hk hkP b
  let βrow:=full β (retained C.p C.H ζ s)
  let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
  let V := fun x (y:ArraySpace (Total C.p C.H+1) d)=>E (x,keep (select (p:=C.p) (h:=h)) (hA ▸ y))
  let G := fun q=>ENNReal.ofReal (‖row q‖^2)
  have mG:Measurable G := (hcont.measurable.norm.pow_const 2).ennreal_ofReal
  have hPull := VisitTerminalRoughBPPullAtHeight.actual (grid:=C.p) C.frame depth ξ hist step time
    C.p1 H g₁ g₂ ζ hp E hE hs hT G mG
  have hM := VisitStackAuxiliaryBPActualRootOriginal.actual C H Λ J (hJ.of_le (by norm_num)) ζ hp
    g₁ g₂ θ hθ E k hk hkP hLaw
  have hRows : ∀ᵐ x ∂Λ.fst,∀ᵐ y ∂(sourceRetainedJoint (Λ.condKernel x) (axis β βrow) β).fst,
      ‖row (pack (V x y))‖^2=∑i,(residual (Λ.condKernel x) β βrow
        (bareScore C (1/2) x i) (scoreN C (1/2) x i) y)^2 := by
    exact hM.mono (fun _ hx=>ae_of_all _ hx)
  refine ⟨hcont.measurable,?_⟩
  have res := VisitTerminalRoughBPRowPull.initial_lag C (1/2) Λ ζ s p μ η row V hPull hRows
  exact res.trans_le (VisitTerminalRoughRowPrice.initial_price C ht u Λ ν hKL ζ
    (sampleLength_small g₁ g₂) hp hm hg hK)
end
end ColdStartV13.VisitTerminalRoughCanonicalRootRowBound
#print axioms ColdStartV13.VisitTerminalRoughCanonicalRootRowBound.actual
