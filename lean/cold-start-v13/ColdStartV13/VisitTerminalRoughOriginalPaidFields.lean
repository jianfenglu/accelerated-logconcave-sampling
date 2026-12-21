import ColdStartV13.VisitTerminalRoughCanonicalSource
import ColdStartV13.VisitTerminalRoughCanonicalRootRowBound
import ColdStartV13.VisitTerminalRoughCanonicalLocalRowBound
import ColdStartV13.VisitTerminalRoughBPFisher

namespace ColdStartV13.VisitTerminalRoughOriginalPaidFields
open Set Filter Real MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitStackAuxiliaryCompactColumn (reduceAt reduceAt_mem)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M paths paths_inj)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitTerminalNativeTail (Choice gaussianLocal gaussianInitialScore)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (position momentum)
open ColdStartV13.VisitTerminalActualUpperLaw (Block pack unpack)
open ColdStartV13.VisitTerminalCalibratedDirect (hi)
open ColdStartV13.VisitTerminalSourceRelativeDensity (dens)
open ColdStartV13.VisitTerminalSourcePositionFisher (intrinsic)
open ColdStartV13.VisitTerminalCombinedRoughCap (rms)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.GibbsCurvature
open ColdStartV13.HeatTail (heatLaw)
open scoped ENNReal NNReal ContDiff Gradient ProbabilityTheory
noncomputable section
set_option maxHeartbeats 950000
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size
local notation "γ" => stdGaussian X

/-- The exact existing physical moments and likelihood score useful for
the two upper conditional expectations, at any already chosen original k.
This provides the integrability inputs without asking the score geometry
to choose a new likelihood or replay any raw phase construction. -/
theorem actual (C:Data d)(H:C.H=h+1)(u:C.ClockChoice)
    (depth:ℕ){ξ:ℝ}(hξ:0<ξ)(hist:ℕ→ℝ×ℝ)(step time:ℕ)
    (g₁ g₂:ℝ)(ζ:Reduction C.p C.H) {p:ℝ}(hp:p∈Icc 10 (endPoint C.L+4))
    (θ₀:X→X≃ᵐX)(th₀:VisitCoefficientInitialNativeLag.Matches C (1/2) θ₀)
    (θ:N C.p h→X→(X×X)≃ᵐ(X×X))
    (th:∀w:N C.p h,
      let i:=root C w
      let a:=branch C H w
      let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
      VisitCoefficientLocalNativeLag.Matches C hr.1 hr.2 false (u i a) (θ w))
    (E:State d (M C.p h)≃State d (M C.p h))
    (hE:Continuous E)(hEinv:Continuous E.symm)
    (hs:∀x,peek (Fin.last (physicalCount C.p h+Wn C.p h)) (E x)=
      peek (Fin.last (physicalCount C.p h+Wn C.p h)) x)
    (hT:∀x v,E (x+atom (Fin.last (physicalCount C.p h+Wn C.p h)) v)=
      E x+atom (Fin.last (physicalCount C.p h+Wn C.p h)) v)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀x,0<k x) :
    let Λ:=phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let T:=gibbs (scaledPotential C.U C.a)
    let J₀:=smoothedPotential T 1
    let ν:=heatLaw T 1
    let β:=precisionGain p
    let s:=sampleLength (1/16) g₁ g₂
    let ζh:Reduction C.p (h+1):=H ▸ ζ
    let m:=physicalCount C.p h+Wn C.p h
    let e:=paddedRows_length C.p (h+1) (Wn C.p h) g₁ g₂
    let R:=fun j=>reduceAt ζh (j.cast e)
    let η : Fin m→ℝ:=fun j=>reduced (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂) R (j.cast e.symm)
    let b:=observedColumn (spareCompletion η) (Fin.last m) β
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw C.frame depth ξ hist step (h+1) (Wn C.p h) time g₁ g₂ (paths C.p h) R)).map E
    let Y:=fun z:State d (m+1)=>z.1
    let rows₀:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let S₁:=fun z:State d (m+1)=>peek (Fin.last m) z
    let O:=hi Y rows₀ S₁ η p
    let τ:=μ.prod γ
    let K:=(klDiv Λ (ν.prod γ)).toReal-(klDiv Λ.fst ν).toReal
    let W:=ENNReal.ofReal (2+4*(C.q⁻¹)^110*K)
    let u₀:=VisitTerminalRoughSelectedFisher.score k J₀ ∘ VisitTerminalRoughBPFisher.decode b E
    let vr:=VisitStackAuxiliaryBPActualRootView.rootView C (1/2) E θ₀ (rel J₀ k b)
    let vl:=fun q w=>VisitStackAuxiliaryBPActualRowView.localView C w g₁ g₂ E (θ w) false (rel J₀ k b) q
    (momentumObservedLaw Λ β (sqrt (1-β^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k →
    gaussianInitialScore C (1/2) Λ≤1 →
    (∀w,gaussianLocal C u Λ ⟨root C w,branch C H w,false⟩ ζ s p .lag≤1) →
    0≤K ∧ MemLp (u₀ ∘ O) 2 τ ∧
    Measurable vr ∧ (∀w,Measurable (fun q=>vl q w)) ∧
    (∫⁻ t,ENNReal.ofReal (‖vr (O t)‖^2) ∂τ)≤W ∧
    ∀w,(∫⁻ t,ENNReal.ofReal (‖vl (O t) w‖^2) ∂τ)≤W := by
  intro Λ T J₀ ν β s ζh m e R η b μ Y rows₀ S₁ O τ K W u₀ vr vl lk gh₀ gh
  obtain ⟨hν,hJ₀,lJ₀,hKL,hK,P,lP,cP,pP,_⟩ := VisitTerminalRoughCanonicalSource.actual C depth hξ hist step
  let : IsProbabilityMeasure ν:=hν
  have hR₀(j):0≤R j := (reduceAt_mem ζh (j.cast e)).1
  have hR₁(j):R j≤1 := (reduceAt_mem ζh (j.cast e)).2
  have iu:MemLp (u₀ ∘ O) 2 τ := (VisitTerminalRoughBPFisher.actual C.frame depth hξ hist step
    (h+1) (Wn C.p h) time C.p1 g₁ g₂ (paths C.p h) (paths_inj C.p h)
    R hR₀ hR₁ hp.1 k P hk pk cP.continuous (fun x=>(pP x).le)
    J₀ lJ₀ e E hE hEinv hs hT lP lk).1
  have hmP:p≤endPoint C.L+6 := hp.2.trans (by linarith)
  have ht:(1/2:ℝ)∈Icc (0:ℝ) (1/2) := ⟨by norm_num,le_rfl⟩
  obtain ⟨dr,br⟩:=VisitTerminalRoughCanonicalRootRowBound.actual C H u depth ξ hist step time
    ν J₀ hJ₀ ζ hp.1 hmP g₁ g₂ θ₀ th₀ E hE hEinv hs hT k hk pk lk hKL hK gh₀
  have hl (w:N C.p h) :
      Measurable (fun q=>vl q w) ∧ (∫⁻ t,ENNReal.ofReal (‖vl (O t) w‖^2) ∂τ)≤W :=
    VisitTerminalRoughCanonicalLocalRowBound.actual C H w u depth ξ hist step time ν
      J₀ hJ₀ ζ ht hp.1 hmP g₁ g₂ (θ w) E hE hEinv hs hT k hk pk lk (th w) hKL hK (gh w)
  exact ⟨hK,iu,dr,(fun w=>(hl w).1),br,(fun w=>(hl w).2)⟩
end
end ColdStartV13.VisitTerminalRoughOriginalPaidFields
#print axioms ColdStartV13.VisitTerminalRoughOriginalPaidFields.actual
