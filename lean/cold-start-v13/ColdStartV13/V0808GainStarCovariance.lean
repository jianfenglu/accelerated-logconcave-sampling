import ColdStartV13.V0808GainStarUpperPair

/-! Exact covariance for normal physical gain windows. -/
namespace ColdStartV13.V0808GainStarCovariance
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitNativeTraceRead (atom peek peek_atom)
open ComparisonPhysicalDraws (readBlock frozenImpulse)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open V0808GainPhysicalSplitMap (split erase split_cont)
open V0808GainConditionalHaar.SideMap (side side_measurable)
open V0808GainConditionalHaar.SideReference (rejoin_side_split)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.NativeConditional (sideTotal)
open V0808GainConditionalHaar.SideFibres (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open V0808GainConditionalHaar.SideObservation (observeKernel observeKernel_markov)
open V0808GainUpperSideThinMap (fibreMap)
open V0808GainUpperSideThinLog (sidePotential conditionalLog)
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarPreshearPayoff (starCoeff)
open V0808GainUniformPhysicalTangent (uniform test)
open V0808GainB2IntegratedGeometry (spare spare_sq_le)
open V0808GainB2WholeTable.Radius (physicalRadius bounds)
open V0808GainNativeWindowB2Charge (window fixedArray)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open VisitFiniteGaussianProjection (TameRatio)
open VisitPhysicalDiagonalMark (scale)
open VisitPositionAugmentedHessian (hNRoot)
open VisitPositionHessianRoot (hessianRoot)
open VisitNativeAugmentedTest (intoN tested_budget)
open VisitPositionMixedScore (posScore posScore_eq_gradient momScore)
open VisitRetainedPositionScore (upperPositionScore)
open VisitMomentumCurvatureContraction (weightedScore)
open VisitClockCurvatureInput (weighted_momScore_eq)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open VisitMomentumRegression (absoluteGain)
open VisitActualNativeMomentumEnergy (observedMark rawRead rawRead_meas)
open VisitActualPhaseMomentumL2 (score continuous_score phase_energy)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSparePhysical (precisionGain)
open VisitJointPhaseWhite (Joint)
open V0808CanonicalOldLikelihood (canonical)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitNativeTranslatedReference (ref)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonMomentStep (beforeNoiseLaw)
open HeatTail (heatLaw)
open HeatEndpoint (isProbabilityMeasure_heatLaw)
open V0808PaidGainHessian (prior root root_geometry)
open V0808OldPositionFisher (potential)
open V0808GainStarUpperPositionFull (upper)
open V0808GainStarUpperPositionPrice (charge)
open KineticCanonicalFisherHistory (canonicalFisher)
open RandomLengthDisintegration (pastLengths)
open V0808GainStarUpperPair (pairCost)
open private rpos rle radius upperGain from ColdStartV13.V0808GainStarUpperPair
open scoped ENNReal ContDiff BigOperators MeasureTheory ProbabilityTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "R₀" => Real.sqrt (3/4:ℝ)

/-- The precise heat-curvature term; the raw normalized score sees the
same selected finite-precision E as the paired mark. -/
def covariance (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (ζ : Reduction C.p C.H) (k : ℝ→Joint X→ℝ)
    (s p : ℝ) (y : S C) : ℝ≥0∞ :=
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let z := observedMark (k p) p b E y
  ENNReal.ofReal (‖root C R₀ rpos (y.1+(lift c).adjoint y.2) (spare C ζ s p • z)‖^2)

theorem point (C : Data d) (H : C.H=h+1)
    (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1) (f₁ : S C→ℝ)
    [IsMarkovKernel (canonicalSpare (Fin.last (physicalCount C.p h+size C.p h)) f₁)]
    (k : ℝ→Joint X→ℝ) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (hp : 10≤p) (y : S C) :
    let j := Fin.last (physicalCount C.p h+size C.p h)
    let w := side (split j y)
    let ζθ := uniform ζ θ
    let D := (lift (d:=d) c).adjoint
    let b := column (H ▸ ζθ : Reduction C.p (h+1)) s p
    let f := obs E (raw (k p) b)
    let κ := (canonicalSpare j f₁).comap (fun x : X=>(x,w.1)) (measurable_id.prodMk measurable_const)
    let J := sidePotential (prior C) (R₀^2) D w.1
    let A₀ := positionOffset j w.1 f₁ (sideTotal j w.1 f₁) J
    let β := upperGain C H ζθ s p
    let L := Function.uncurry (relativeJointLog κ A₀ β)
    TameRatio f 1 →
    L=conditionalLog (prior C) (R₀^2) D j w.1 f (sideTotal j w.1 f) →
    momScore L w.2=(precisionGain p*b j) • observedMark (k p) p b E (fibreMap j w.1 w.2) →
    pairCost C H E c ζ θ f₁ s p w =
      2*ENNReal.ofReal (‖upper C H E c ζθ k s p y‖^2)+
      2*covariance C H E c ζθ k s p y+window C H E ζ θ k 1 s p y := by
  intro j w ζθ D b f κ J A₀ β L hf he hMomentum
  let z := observedMark (k p) p b E y
  let Z := spare C ζθ s p • z
  let jC := V0808GainStaticCurvature.potential_C2 C rpos D w.1
  let R := radius (h:=h) C
  let v := test (H ▸ ζ : Reduction C.p (h+1)) s
  let N := intoN (fixedMultiplier E R w.1 v)
  let V₁ := weightedScore (κ w.2.1) (hNRoot J jC (fun _=>ContinuousLinearMap.id ℝ X) w.2.1) β w.2.2
  let V₂ := weightedScore (κ w.2.1) (hNRoot J jC N w.2.1) β w.2.2
  let B₂ := window C H E ζ θ k 1 s p y
  let cov : ℝ := ‖hessianRoot J jC w.2.1 Z‖^2
  let U₂ : ℝ≥0∞ := ENNReal.ofReal (‖upper C H E c ζθ k s p y‖^2)
  have hc : c=starCoeff C.p h := hStar.choose_spec.2.1
  have hVar : R₀^2=1-∑i,(c i)^2 := by
    rw [hc,V0808GainStarPreshearPayoff.mass,Real.sq_sqrt (by norm_num : (0:ℝ)≤3/4)]
    norm_num
  have hD (x : X) : D (atom j x).2=0 := by
    change (lift c).adjoint (atom j x).2=0
    rw [hc,V0808GainStarPreshearPayoff.adjoint,peek_atom,ite_eq_right (not_spare none),smul_zero]
  have hside : readBlock j w.1=0 := by
    change peek j (erase j y)=0
    unfold erase
    rw [map_sub,peek_atom,ite_eq_left rfl,sub_self]
  have hRestore : fibreMap j w.1 w.2=y := rejoin_side_split j y
  have hx : w.2.1=y.1 := by
    change (y-atom j (peek j y)).1=y.1
    change y.1-0=y.1
    exact sub_zero _
  have hfC := hf.1
  obtain ⟨_,Cf,Af,_,_,_,hCf,hAf,hcf,_,_,hup,hlo,_⟩ := hf
  have hfP (u : S C) : 0<f u := (mul_pos hAf (Real.exp_pos _)).trans_le (hlo u)
  have hM := V0808GainConditionalHaar.NativeConditional.sideTotal_pos
    j w.1 f hfC.continuous hfP hCf hcf hup
  have hRpos : 0<R₀^2 := sq_pos_of_pos rpos
  have hRef := VisitTestedScorePrice.reference_ratio (prior C) hRpos D
  have hRefC : ContDiff ℝ 1 (ref (prior C) (R₀^2) D) := hRef.smooth.of_le (by norm_num)
  have hNative : Differentiable ℝ (fun u=>Real.log (f u/ref (prior C) (R₀^2) D u)) :=
    ((hfC.div hRefC (fun u=>(hRef.pos u).ne')).log
      (fun u=>(div_pos (hfP u) (hRef.pos u)).ne')).differentiable_one
  have hL : DifferentiableAt ℝ L w.2 := by
    rw [he,V0808GainUpperSideThinLog.log_eq (prior C) hRpos D j hD w.1 hside f hfP hM]
    exact (((hNative _).hasFDerivAt.comp w.2
      (V0808GainUpperSideThinMap.fibreMap_derivative j w.1 w.2)).add_const _).differentiableAt
  have hU : upperPositionScore (relativeJointLog κ A₀ β) w.2.1 w.2.2=
      upper C H E c ζθ k s p y := by
    (rw [show upperPositionScore (relativeJointLog κ A₀ β) w.2.1 w.2.2=posScore L w.2
      from (posScore_eq_gradient L w.2 hL).symm,he,hVar]; rfl)
  have hρ : precisionGain p*b j=spare C ζθ s p :=
    V0808GainNativeHighCostSplit.spare_eq C H ζ θ hs hp
  rw [hRestore,hρ] at hMomentum
  change momScore L w.2=Z at hMomentum
  have hPSD : ∀x u,0≤fderiv ℝ (fderiv ℝ J) x u u :=
    V0808GainStaticCurvature.potential_psd C rpos rle D w.1
  have hV₁ : ‖V₁‖^2=cov := by
    let idField : X→X→L[ℝ]X := fun _=>ContinuousLinearMap.id ℝ X
    have htest := VisitPositionAugmentedHessian.hNRoot_budget J jC hPSD idField w.2.1 Z
    change ‖weightedScore (κ w.2.1) (hNRoot J jC idField w.2.1) β w.2.2‖^2=cov
    rw [←weighted_momScore_eq κ A₀ β (hNRoot J jC idField) w.2 hL,hMomentum]
    simpa [cov,idField] using htest
  have hV₂ : ENNReal.ofReal (‖V₂‖^2)=ENNReal.ofReal cov+B₂ := by
    have hwpt : (y.1,w.2.2)=w.2 := Prod.ext hx.symm rfl
    have hw := V0808GainNativeHighCostSplit.actual C H E hE hI ζ θ k 1 s p y κ A₀ J jC hPSD
      β w.2.2 (by rw [hwpt]; exact hL) (by rw [hwpt]; exact hMomentum)
    change ENNReal.ofReal ((1:ℝ)^2*‖weightedScore (κ y.1) (hNRoot J jC N y.1) β w.2.2‖^2)=
      ENNReal.ofReal ((1:ℝ)^2*‖hessianRoot J jC y.1 Z‖^2)+B₂ at hw
    simpa only [V₂,cov,hx,one_pow,one_mul] using hw
  have hDa : D w.1=D y.2 := by
    change D (y.2-(atom j (peek j y)).2)=D y.2
    rw [map_sub,hD,sub_zero]
  have hRead : ENNReal.ofReal cov=covariance C H E c ζθ k s p y := by
    calc
      _=ENNReal.ofReal (‖root C R₀ rpos (w.2.1+D w.1) Z‖^2) :=
        congrArg ENNReal.ofReal
          (V0808GainStaticCurvature.squared C rpos rle D w.1 w.2.1 Z)
      _=ENNReal.ofReal (‖root C R₀ rpos (y.1+D y.2) Z‖^2) :=
        congrArg (fun x : X=>ENNReal.ofReal (‖root C R₀ rpos x Z‖^2))
          (congrArg₂ (fun x v : X=>x+v) hx hDa)
      _=_ := rfl
  calc
    _ = U₂+ENNReal.ofReal cov+(U₂+(ENNReal.ofReal cov+B₂)) := by
      change ENNReal.ofReal (‖upperPositionScore (relativeJointLog κ A₀ β) w.2.1 w.2.2‖^2)+
        ENNReal.ofReal (‖V₁‖^2)+(ENNReal.ofReal (‖upperPositionScore (relativeJointLog κ A₀ β) w.2.1 w.2.2‖^2)+
          ENNReal.ofReal (‖V₂‖^2))=_
      rw [hU,hV₁,hV₂]
    _ = _ := by
      rw [hRead]
      change _=2*U₂+2*covariance C H E c ζθ k s p y+B₂
      simp only [two_mul]
      ac_rfl

end
end ColdStartV13.V0808GainStarCovariance
#assert_standard_axioms ColdStartV13.V0808GainStarCovariance.point
