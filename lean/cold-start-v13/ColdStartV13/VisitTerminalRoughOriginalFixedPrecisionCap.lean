import ColdStartV13.VisitTerminalRoughActualViewsCap
import ColdStartV13.VisitTerminalRoughCanonicalRootRowBound
import ColdStartV13.VisitTerminalRoughCanonicalLocalRowBound
import ColdStartV13.VisitTerminalRoughBPSourceMoments
import ColdStartV13.VisitTerminalRoughOriginalZCE
import ColdStartV13.VisitTerminalOriginalCompactEta

namespace ColdStartV13.VisitTerminalRoughOriginalFixedPrecisionCap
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
open scoped ENNReal NNReal ContDiff Gradient ProbabilityTheory
noncomputable section
set_option maxHeartbeats 950000
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size
local notation "γ" => stdGaussian X

/-- At a physical finite precision, all numerical terms of the actual
noisy-row crude cap follow from the original law and paid rooted views.
The remaining geometric input is stated precisely as the two original
selected-k CEs and one same-chart test of the corrected covectors. -/
theorem actual (C:Data d)(H:C.H=h+1)(u:C.ClockChoice)
    (depth:ℕ){ξ:ℝ}(hξ:0<ξ)(hist:ℕ→ℝ×ℝ)(step time:ℕ)
    (ν:Measure X)[IsProbabilityMeasure ν](P:Joint X→ℝ)(hP:Continuous P)(pP:∀x,0≤P x)
    (J₀:X→ℝ)(hJ₀:ContDiff ℝ 2 J₀){K₀:NNReal}(lJ₀:LipschitzWith K₀ (gradient J₀))
    (T:Measure X)[IsProbabilityMeasure T]{r:ℝ}(hr:0<r)
    (J:X→ℝ)(hJ:ContDiff ℝ 4 J)(jPSD:∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    {Kf:NNReal}(lJ:LipschitzWith Kf (gradient J))
    (hsqrt:∀y,‖hessianRoot J (hJ.of_le (by norm_num)) y‖≤sqrt C.a)
    (g₁ g₂:ℝ)(ζ:Reduction C.p C.H) {p:ℝ}(hp:p∈Icc 10 (endPoint C.L+4))
    (θ₀:X→X≃ᵐX)(th₀:VisitCoefficientInitialNativeLag.Matches C (1/2) θ₀)
    (θ:N C.p h→X→(X×X)≃ᵐ(X×X))
    (th:∀w:N C.p h,
      let i:=root C w
      let a:=branch C H w
      let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
      VisitCoefficientLocalNativeLag.Matches C hr.1 hr.2 false (u i a) (θ w))
    (E:State d (M C.p h)≃State d (M C.p h))
    (hE:ContDiff ℝ 3 E)(hEinv:ContDiff ℝ 3 E.symm)
    (hs:∀x,peek (Fin.last (physicalCount C.p h+Wn C.p h)) (E x)=
      peek (Fin.last (physicalCount C.p h+Wn C.p h)) x)
    (hT:∀x v,E (x+atom (Fin.last (physicalCount C.p h+Wn C.p h)) v)=
      E x+atom (Fin.last (physicalCount C.p h+Wn C.p h)) v)
    (f:State d (M C.p h)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z) :
    let Λ:=phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let β:=precisionGain p
    let s:=sampleLength (1/16) g₁ g₂
    let ζh:Reduction C.p (h+1):=H ▸ ζ
    let m:=physicalCount C.p h+Wn C.p h
    let e:=paddedRows_length C.p (h+1) (Wn C.p h) g₁ g₂
    let R:=fun j=>reduceAt ζh (j.cast e)
    let η : Fin m→ℝ:=fun j=>reduced (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂) R (j.cast e.symm)
    let b:=observedColumn (spareCompletion η) (Fin.last m) β
    let i₀ : Fin m:=⟨0,by
      change 0<physicalCount C.p h+Wn C.p h
      have hp0:0<physicalCount C.p h:=Nat.zero_lt_succ _
      omega⟩
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw C.frame depth ξ hist step (h+1) (Wn C.p h) time g₁ g₂ (paths C.p h) R)).map E
    let Y:=fun z:State d (m+1)=>z.1
    let rows₀:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let S₁:=fun z:State d (m+1)=>peek (Fin.last m) z
    let O:=hi Y rows₀ S₁ η p
    let τ:=μ.prod γ
    let U₀:=position f J
    let Z₀:=momentum f (ldir η)
    let F₀:=momentum f (act η-ldir η)
    let HZ:=VisitTerminalTrueCurvaturePrice.marked Y (hessianRoot J (hJ.of_le (by norm_num))) Z₀
    let upper:=VisitTerminalTrueCurvaturePrice.upper μ Y rows₀ S₁
    let I:=rms Λ (intrinsic (dens P) J₀)
    let K:=(klDiv Λ (ν.prod γ)).toReal-(klDiv Λ.fst ν).toReal
    let Llaw:=momentumObservedLaw Λ β (sqrt (1-β^2))
    IsProbabilityMeasure μ → HasMoment μ → fourth μ f≠⊤ →
    μ=densityLaw (vol d (m+1)) f →
    Λ.map (WithLp.toLp 2)=densityLaw volume P → klDiv Λ (ν.prod γ)≠⊤ → 0≤K →
    gaussianInitialScore C (1/2) Λ≤1 →
    (∀w,gaussianLocal C u Λ ⟨root C w,branch C H w,false⟩ ζ s p .lag≤1) →
    (∀(k:Joint X→ℝ), ContDiff ℝ 2 k→(∀x,0<k x)→
      Llaw.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
      let u₀:=VisitTerminalRoughSelectedFisher.score k J₀ ∘ VisitTerminalRoughBPFisher.decode b E
      let vr:=VisitStackAuxiliaryBPActualRootView.rootView C (1/2) E θ₀ (rel J₀ k b)
      let vl:=fun q w=>VisitStackAuxiliaryBPActualRowView.localView C w g₁ g₂ E (θ w) false (rel J₀ k b) q
      ∃δ he:Block d m→X, AEStronglyMeasurable (δ ∘ O) τ ∧ AEStronglyMeasurable (he ∘ O) τ ∧
        τ[(U₀ ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[τ] (fun t=>u₀ (O t)+δ (O t)) ∧
        τ[(F₀ ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[τ]
          (fun t=>he (O t)-((1/2:ℝ)*η i₀) • (u₀ (O t)+δ (O t))) ∧
        ∀ᵐ t ∂τ,‖δ (O t)‖^2+‖he (O t)‖^2≤
          (C.q⁻¹)^23*(‖vr (O t)‖^2 + ∑ w,‖vl (O t) w‖^2)) →
    upper U₀ η p+upper F₀ η p+2*upper HZ η p+3*C.a*upper F₀ η p+
      (2:ℝ)^(-4*(C.L:ℝ))≤(2:ℝ)^(20*(C.L:ℝ))*(1+I+K) := by
  have hEq : h=C.H-1 := by omega
  subst h
  intro Λ β s ζh m e R η b i₀ μ Y rows₀ S₁ O τ U₀ Z₀ F₀ HZ upper I K Llaw
    hμP hm h4 hμ lp hKL hK gh₀ gh hGeom
  let : IsProbabilityMeasure μ := hμP
  have hη : ∑j,(η j)^2≤1/128 := (VisitTerminalOriginalCompactEta.actual C.p1 g₁ g₂ ζh).1
  have hR₀(j):0≤R j := (reduceAt_mem ζh (j.cast e)).1
  have hR₁(j):R j≤1 := (reduceAt_mem ζh (j.cast e)).2
  obtain ⟨k,hk,pk,lk,iu,bu,iz,bz⟩:=VisitTerminalRoughBPSourceMoments.actual
    C.frame depth hξ hist step (C.H-1+1) (Wn C.p (C.H-1)) time C.p1 g₁ g₂ _ (paths_inj C.p (C.H-1))
    R hR₀ hR₁ hp.1 P hP pP J₀ lJ₀ ν e E hE.continuous hEinv.continuous hs hT lp hKL hK
  have hmP:p≤endPoint C.L+6 := hp.2.trans (by linarith)
  have ht:(1/2:ℝ)∈Icc (0:ℝ) (1/2) := ⟨by norm_num,le_rfl⟩
  obtain ⟨dr,br⟩:=VisitTerminalRoughCanonicalRootRowBound.actual C H u depth ξ hist step time ν
    J₀ hJ₀ ζ hp.1 hmP g₁ g₂ θ₀ th₀ E hE.continuous hEinv.continuous hs hT k hk pk lk hKL hK gh₀
  let vr:=VisitStackAuxiliaryBPActualRootView.rootView C (1/2) E θ₀ (rel J₀ k b)
  let vl:=fun q w=>VisitStackAuxiliaryBPActualRowView.localView C w g₁ g₂ E (θ w) false (rel J₀ k b) q
  have hLocal (w:N C.p (C.H-1)) :
      Measurable (fun z=>vl z w) ∧
        (∫⁻ t,ENNReal.ofReal (‖vl (O t) w‖^2) ∂τ)≤ENNReal.ofReal (2+4*(C.q⁻¹)^110*K) :=
    VisitTerminalRoughCanonicalLocalRowBound.actual C H w u depth ξ hist step time ν
      J₀ hJ₀ ζ ht hp.1 hmP g₁ g₂ (θ w) E hE.continuous hEinv.continuous hs hT k hk pk lk (th w) hKL hK (gh w)
  have eZ:=VisitTerminalRoughOriginalZCE.actual C.frame depth ξ hist step (C.H-1+1) (Wn C.p (C.H-1))
    time C.p1 g₁ g₂ (paths C.p (C.H-1)) (paths_inj C.p (C.H-1)) R hR₀ hR₁
    hp.1 k hk pk T hr e E hE hEinv hs hT f hf hf₀ J lJ hμP hm h4 hμ hη lk iz
  obtain ⟨δ,he,md,mh,eU,eF,hTest⟩:=hGeom k hk pk lk
  exact VisitTerminalRoughActualViewsCap.actual C μ hm f hf hf₀ h4 η i₀ hη J hJ jPSD lJ hsqrt
    hp (integral_nonneg (fun _=>sq_nonneg _)) hK _ δ he _ vr vl
    iu md mh dr (fun w=>(hLocal w).1) eU eF eZ bu bz hTest br (fun w=>(hLocal w).2)
end
end ColdStartV13.VisitTerminalRoughOriginalFixedPrecisionCap
#print axioms ColdStartV13.VisitTerminalRoughOriginalFixedPrecisionCap.actual
