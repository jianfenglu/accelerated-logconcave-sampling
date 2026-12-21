import ColdStartV13.VisitTerminalRoughOriginalFixedPrecisionCap
import ColdStartV13.VisitTerminalRoughCanonicalSource
import ColdStartV13.VisitTerminalOriginalTargetReference

namespace ColdStartV13.VisitTerminalRoughOriginalWindowCap
open Set Filter Real MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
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
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalPaddedFrame (ncol rho)
open ColdStartV13.VisitGeneralMixedNormalize (price)
open ColdStartV13.VisitPrecisionAverage (average)
open scoped ENNReal NNReal ContDiff Gradient ProbabilityTheory RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 950000
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size
local notation "γ" => stdGaussian X

/-- Uniform true physical precision-cap, with the same old phase version
P across the full original p-window. Geometry is applied to the exact
selected likelihood of each finite-p law, without selecting new I/K. -/
theorem actual (C:Data d)(H:C.H=h+1)(u:C.ClockChoice)
    (depth:ℕ){ξ:ℝ}(hξ:0<ξ)(hist:ℕ→ℝ×ℝ)(step time:ℕ)
    (g₁ g₂:ℝ)(ζ:Reduction C.p C.H)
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
    let T:=gibbs (scaledPotential C.U C.a)
    let ν:=heatLaw T 1
    let J₀:=smoothedPotential T 1
    let r:=sqrt (1-(1/2:ℝ)^2)
    let J:=smoothedPotential T r
    let s:=sampleLength (1/16) g₁ g₂
    let ζh:Reduction C.p (h+1):=H ▸ ζ
    let m:=physicalCount C.p h+Wn C.p h
    let e:=paddedRows_length C.p (h+1) (Wn C.p h) g₁ g₂
    let R:=fun j=>reduceAt ζh (j.cast e)
    let η : Fin m→ℝ:=fun j=>reduced (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂) R (j.cast e.symm)
    let i₀ : Fin m:=⟨0,by
      change 0<physicalCount C.p h+Wn C.p h
      have hp0:0<physicalCount C.p h:=Nat.zero_lt_succ _
      omega⟩
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw C.frame depth ξ hist step (h+1) (Wn C.p h) time g₁ g₂ (paths C.p h) R)).map E
    let Y:=fun z:State d (m+1)=>z.1
    let rows₀:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let S₁:=fun z:State d (m+1)=>peek (Fin.last m) z
    IsProbabilityMeasure μ → HasMoment μ → μ=densityLaw (vol d (m+1)) f →
    fourth μ f≠⊤ →
    gaussianInitialScore C (1/2) Λ≤1 →
    (∀ p:ℝ,10≤p→∀w,gaussianLocal C u Λ ⟨root C w,branch C H w,false⟩ ζ s p .lag≤1) →
    (∀p∈Icc (10:ℝ) (endPoint C.L+4),
      let β:=precisionGain p
      let b:=observedColumn (spareCompletion η) (Fin.last m) β
      let O:=hi Y rows₀ S₁ η p
      let τ:=μ.prod γ
      let U₀:=position f J
      let F₀:=momentum f (act η-ldir η)
      let Llaw:=momentumObservedLaw Λ β (sqrt (1-β^2))
      ∀(k:Joint X→ℝ),ContDiff ℝ 2 k→(∀x,0<k x)→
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
    ∃ P:Joint X→ℝ,Λ.map (WithLp.toLp 2)=densityLaw volume P ∧
    ∃ hJ:ContDiff ℝ 4 J,
    let I:=rms Λ (intrinsic (dens P) J₀)
    let K:=(klDiv Λ (ν.prod γ)).toReal-(klDiv Λ.fst ν).toReal
    let U:=position f J
    let F₀:=momentum f (act η-ldir η)
    let HZ:=VisitTerminalTrueCurvaturePrice.marked Y (hessianRoot J (hJ.of_le (by norm_num)))
      (momentum f (ldir η))
    let upper:=VisitTerminalTrueCurvaturePrice.upper μ Y rows₀ S₁
    0≤I ∧ 0≤K ∧
    ∀p∈Icc (10:ℝ) (endPoint C.L+4),
      upper U η p+upper F₀ η p+2*upper HZ η p+3*C.a*upper F₀ η p+
        (2:ℝ)^(-4*(C.L:ℝ))≤(2:ℝ)^(20*(C.L:ℝ))*(1+I+K) := by
  intro Λ T ν J₀ r J s ζh m e R η i₀ μ Y rows₀ S₁ hμP hm hμ h4 gh₀ gh hGeom
  have hTf : Integrable (fun x=>exp (-(scaledPotential C.U C.a) x)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode)
  let : IsProbabilityMeasure T:=gibbs_probability hTf
  obtain ⟨hν,hJ₀,lJ₀,hKL,hK,P,lP,cP,pP,hI⟩ := VisitTerminalRoughCanonicalSource.actual C depth hξ hist step
  let : IsProbabilityMeasure ν:=hν
  have hr : 0<r := Real.sqrt_pos.2 (by norm_num)
  have hr1 : r≤1 := by
    have hr2:r^2=1-(1/2:ℝ)^2:=Real.sq_sqrt (by norm_num)
    nlinarith only [hr2,sq_nonneg (r-1)]
  obtain ⟨hJF,_,_,_,_,lJF,jPSD,hH⟩ :=
    VisitTerminalOriginalTargetReference.actual C.hk C.pars.1 C.hsc C.hU C.hlip C.x₀ C.hmode hr hr1
  refine ⟨P,lP,hJF,hI,hK,?_⟩
  intro p hp
  exact VisitTerminalRoughOriginalFixedPrecisionCap.actual C H u depth hξ hist step time ν
    P cP.continuous (fun x=>(pP x).le) J₀ hJ₀ lJ₀ T hr J hJF jPSD lJF hH g₁ g₂ ζ hp
    θ₀ th₀ θ th E hE hEinv hs hT f hf hf₀ hμP hm h4 hμ lP hKL hK
    gh₀ (gh p hp.1) (hGeom p hp)
end
end ColdStartV13.VisitTerminalRoughOriginalWindowCap
#print axioms ColdStartV13.VisitTerminalRoughOriginalWindowCap.actual
