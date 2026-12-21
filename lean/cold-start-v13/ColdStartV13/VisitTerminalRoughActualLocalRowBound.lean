import ColdStartV13.VisitTerminalRoughBPPullAtHeight
import ColdStartV13.VisitTerminalRoughBPRowPull
import ColdStartV13.VisitStackAuxiliaryBPActualLocalOriginal

namespace ColdStartV13.VisitTerminalRoughActualLocalRowBound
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

/-- True complete local-row numerical price on the literal original hi.
The same k and C are retained throughout; the physical compact A.E. mark
is the audited localView, not an independent Gaussian block. The only
measurability field is that very same local view. -/
theorem actual (C:Data d) (H:C.H=h+1) (w:N C.p h) (u:C.ClockChoice) (term:Bool)
    (depth:ℕ) (ξ:ℝ) (hist:ℕ→ℝ×ℝ) (step time:ℕ) (ν:Measure X) [IsProbabilityMeasure ν]
    (J:X→ℝ)(hJ:ContDiff ℝ 1 J) (ζ:Reduction C.p C.H)
    {t p:ℝ}(ht:t∈Icc (0:ℝ) (1/2))(hp:10≤p)(hm:p≤endPoint C.L+6)
    (g₁ g₂:ℝ)(θ:X→(X×X)≃ᵐ(X×X))
    (E:State d (M C.p h)≃State d (M C.p h))
    (_hE:Continuous E)
    (_hs:∀x,peek (Fin.last (physicalCount C.p h+Wn C.p h)) (E x)=
      peek (Fin.last (physicalCount C.p h+Wn C.p h)) x)
    (_hT:∀x v,E (x+atom (Fin.last (physicalCount C.p h+Wn C.p h)) v)=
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
    let row:=VisitStackAuxiliaryBPActualRowView.localView C w g₁ g₂ E θ term (rel J k b)
    let K:=(klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal
    let a : Choice C := ⟨root C w,branch C H w,term⟩
    let hr:=ColdStartV13.ComparisonTableTree.radius_bounds C.frame.q_pos C.frame.q_ceil a.root.val (List.ofFn a.address.2)
    (momentumObservedLaw Λ β (Real.sqrt (1-β^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k →
    Matches C hr.1 hr.2 term (u a.root a.address) θ →
    Measurable row →
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ → 0≤K →
    gaussianLocal C u Λ a ζ s p .lag≤1 →
    (∫⁻ z,ENNReal.ofReal (‖row (O z)‖^2) ∂μ.prod (stdGaussian X))≤
      ENNReal.ofReal (2+4*(C.q⁻¹)^110*K) := by
  intro Λ β s ζh m e R η b μ O row K a hr hLaw hθ mRow hKL hK hg
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let βrow:=full β (retained C.p C.H ζ s)
  let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
  let V := fun x (y:ArraySpace (Total C.p C.H+1) d)=>E (x,keep (select (p:=C.p) (h:=h)) (hA ▸ y))
  let G := fun q=>ENNReal.ofReal (‖row q‖^2)
  have mG:Measurable G := (mRow.norm.pow_const 2).ennreal_ofReal
  have hPull := VisitTerminalRoughBPPullAtHeight.actual (grid:=C.p) C.frame depth ξ hist step time
    C.p1 H g₁ g₂ ζ hp E _hE _hs _hT G mG
  have hM := VisitStackAuxiliaryBPActualLocalOriginal.actual C H w u term Λ J hJ ζ hp
    g₁ g₂ θ E k hk hkP hLaw hθ
  have hRows : ∀ᵐ x ∂Λ.fst,∀ᵐ y ∂(sourceRetainedJoint (Λ.condKernel x) (axis β βrow) β).fst,
      ‖row (pack (V x y))‖^2=∑i,(residual (Λ.condKernel x) β βrow
        (nativeBare C u a.root a.address a.output .lag x i)
        (localN C u x a.root a.address a.output .lag i) y)^2 := by
    exact hM.mono (fun _ hx=>ae_of_all _ hx)
  have res := VisitTerminalRoughBPRowPull.local_lag C u Λ a ζ s p μ η row V hPull hRows
  exact res.trans_le (VisitTerminalRoughRowPrice.local_price C ht u Λ ν hKL a ζ
    (sampleLength_small g₁ g₂) hp hm hg hK)
end
end ColdStartV13.VisitTerminalRoughActualLocalRowBound
#print axioms ColdStartV13.VisitTerminalRoughActualLocalRowBound.actual

