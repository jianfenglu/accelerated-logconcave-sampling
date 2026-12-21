import ColdStartV13.VisitTerminalOriginalNoisyRowFromGeometry
import ColdStartV13.VisitStackAuxiliaryBPOriginalHGeom

namespace ColdStartV13.VisitTerminalOriginalNoisyRowOnDeck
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

open ColdStartV13.VisitTerminalAllLayers (full earlier)
open ColdStartV13.VisitTerminalAllNodeTape (level B)
open ColdStartV13.VisitTerminalFullArrayPack (native)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTriangularTrace (extend)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
local notation "Pair" => X×X

/-- The original one-noisy-row p average on the canonical fitted deck.
The actual marked log/Jacobian geometry is now consumed, rather than
assumed as an extra two-score conditional expectation callback. -/
theorem actual (C:Data d)(hd:0<d)(H:C.H=h+1)(u:C.ClockChoice)
    (depth:ℕ){ξ:ℝ}(hξ:0<ξ)(hist:ℕ→ℝ×ℝ)(step time:ℕ)
    (g₁ g₂:ℝ)(ζ:Reduction C.p C.H)
    (c:N C.p h→B C.p h d→X)(hc:∀i,ContDiff ℝ 3 (c i))
    (θ₀:X→X≃ᵐX)(th₀:VisitCoefficientInitialNativeLag.Matches C (1/2) θ₀)
    (θ:N C.p h→X→(X×X)≃ᵐ(X×X))
    (hc₀ : ContDiff ℝ 3 (fun a : Pair=>θ₀ a.1 a.2))
    (hc₀I : ContDiff ℝ 3 (fun a : Pair=>(θ₀ a.1).symm a.2))
    (hcL : ∀i,ContDiff ℝ 3 (fun a : X×Pair=>θ i a.1 a.2))
    (hcLI : ∀i,ContDiff ℝ 3 (fun a : X×Pair=>(θ i a.1).symm a.2))
    (th:∀w:N C.p h,
      let i:=root C w
      let a:=branch C H w
      let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
      VisitCoefficientLocalNativeLag.Matches C hr.1 hr.2 false (u i a) (θ w))
    (thone : ∀i,
      let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val.2.1 (rayPath i.val)
      VisitCoefficientLocalNativeLag.Matches C hr.1 hr.2 false ⟨1,by norm_num⟩ (θ i))
    (f:State d (M C.p h)→ℝ)(hf:ContDiff ℝ ω f)(hf₀:∀z,0<f z)(htame:TameRatio f 1)
    (aDegrees:ℕ→ℕ)(jetRatio:∀j,∃D≥0,∀x,‖iteratedFDeriv ℝ j f x‖≤D*(1+‖x‖)^(aDegrees j)*f x)
    {B:ℝ}(hB:0≤B) :
    let m:=physicalCount C.p h+Wn C.p h
    let S:=State d (M C.p h)
    let Rc:=extend (Equiv.refl X) (id : X→X) (fun z=>(θ₀ z).toEquiv)
    let E₀:=(full level c (fun i z=>(θ i z).toEquiv) h).trans (Equiv.prodCongr Rc (Equiv.refl (N C.p h→Pair)))
    let C₀:=native E₀
    let E:=native (E₀.trans (shearPack (1/2)))
    let cRaw:=fun i (x:S)=>c i (earlier level (level i) (VisitTerminalFullArrayPack.pack C.p h d x))
    let Λ:=phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let T:=gibbs (scaledPotential C.U C.a)
    let ν:=heatLaw T 1
    let J₀:=smoothedPotential T 1
    let r:=sqrt (1-(1/2:ℝ)^2)
    let J:=smoothedPotential T r
    let s:=sampleLength (1/16) g₁ g₂
    let ζh:Reduction C.p (h+1):=H ▸ ζ
    let e:=paddedRows_length C.p (h+1) (Wn C.p h) g₁ g₂
    let R:=fun j=>reduceAt ζh (j.cast e)
    let η : Fin m→ℝ:=fun j=>reduced (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂) R (j.cast e.symm)
    let i₀ : Fin m:=⟨0,by
      change 0<physicalCount C.p h+Wn C.p h
      have hp0:0<physicalCount C.p h:=Nat.zero_lt_succ _
      omega⟩
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw C.frame depth ξ hist step (h+1) (Wn C.p h) time g₁ g₂ (paths C.p h) R)).map E
    (∀i x,cRaw i x=centerRay C.frame g₁ g₂ i.val (draw g₁ g₂ (VisitTerminalFullArrayPack.pack C.p h d x))) →
    (∀i x,‖fderiv ℝ (cRaw i) x‖≤4*((C.k:ℝ)+1)) →
    ContDiff ℝ 3 C₀ → ContDiff ℝ 3 C₀.symm → ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm →
    (∀y,‖fderiv ℝ C₀.symm y‖≤(1+9*((M C.p h:ℝ)+1))*(1+(1/2:ℝ))) →
    (∀x,peek (Fin.last m) (E x)=peek (Fin.last m) x) →
    (∀x w,E (x+atom (Fin.last m) w)=E x+atom (Fin.last m) w) →
    IsProbabilityMeasure μ → HasMoment μ → μ=densityLaw (vol d (m+1)) f →
    fourth μ f≤ENNReal.ofReal ((2:ℝ)^(C.L*B)) →
    gaussianInitialScore C (1/2) Λ≤1 →
    (∀ p:ℝ,10≤p→∀w,gaussianLocal C u Λ ⟨root C w,branch C H w,false⟩ ζ s p .lag≤1) →
    ∃ P:Joint X→ℝ,Λ.map (WithLp.toLp 2)=densityLaw volume P ∧
    ∃ hJ:ContDiff ℝ 4 J,
    let I:=rms Λ (intrinsic (dens P) J₀)
    let K:=(klDiv Λ (ν.prod γ)).toReal-(klDiv Λ.fst ν).toReal
    VisitTerminalOriginalNoisyEndpointStatement.Bound C μ f η i₀ B I K J hJ := by
  intro m S Rc E₀ C₀ E cRaw Λ T ν J₀ r J s ζh e R η i₀ μ
    hCenter hCenterR hC₀ hI₀ hE hEinv hInv hs hT hμP hm hμ h4 gh₀ gh
  have h4' : fourth μ f≠⊤ := ne_of_lt (h4.trans_lt ENNReal.ofReal_lt_top)
  apply VisitTerminalOriginalNoisyRowFromGeometry.actual C hd H u depth hξ hist step time
    g₁ g₂ ζ θ₀ th₀ θ th E hE hEinv hs hT f hf hf₀ htame aDegrees jetRatio hB
    hμP hm hμ h4 gh₀ gh
  intro p hp
  exact VisitStackAuxiliaryBPOriginalHGeom.actual C H u depth hξ hist step time g₁ g₂ ζ hp
    c hc θ₀ θ hc₀ hc₀I hcL hcLI th₀ th thone f (hf.of_le (by simp)) hf₀
    hCenter hCenterR hC₀ hI₀ hE hEinv hInv hs hT hμP hm hμ h4' gh₀ (gh p hp.1)
end
end ColdStartV13.VisitTerminalOriginalNoisyRowOnDeck
#print axioms ColdStartV13.VisitTerminalOriginalNoisyRowOnDeck.actual
