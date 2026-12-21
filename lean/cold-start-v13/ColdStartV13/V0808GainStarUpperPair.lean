import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarUpperPositionFull
import ColdStartV13.V0808GainNativeHighCostSplit
import ColdStartV13.V0808GainStaticCurvature
import ColdStartV13.V0808GainExactUpperSide
import ColdStartV13.V0808GainEndpointPricedNative
import ColdStartV13.V0808GainOldEntropy
import ColdStartV13.VisitActualPhaseMomentumL2

/-! The two actual upper score squares used by the whole-tree signed window,
on the common original physical side observation. No absolute value is taken
on individual sides of the signed rate: this is only its high-energy input. -/
namespace ColdStartV13.V0808GainStarUpperPair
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
open RelativeDeBruijn (densityLaw)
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
open scoped ENNReal ContDiff BigOperators MeasureTheory ProbabilityTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "R₀" => Real.sqrt (3/4:ℝ)

private theorem rpos : 0<R₀ := Real.sqrt_pos.mpr (by norm_num)
private theorem rle : R₀≤1 := Real.sqrt_le_one.mpr (by norm_num)

private def radius (C : Data d) : A C→L[ℝ]A C :=
  (scale (d:=d) (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')).toContinuousLinearMap

private def upperGain (C : Data d) (H : C.H=h+1) (ζ : Reduction C.p C.H)
    (s p : ℝ) : ℝ :=
  absoluteGain (∑i,(physicalCoeffs (H ▸ ζ : Reduction C.p (h+1)) s i)^2) p

/-- The exact two upper position scores and exact two weighted momentum
scores of the paired frames, before applying any Cauchy/window inequality. -/
def pairCost (C : Data d) (H : C.H=h+1)
    (E : S C≃S C) (c : Fin (M C.p h)→ℝ) (ζ : Reduction C.p C.H)
    (θ : Icc (0:ℝ) 1) (f₁ : S C→ℝ) (s p : ℝ) (w : A C×(X×X)) : ℝ≥0∞ :=
  let j := Fin.last (physicalCount C.p h+size C.p h)
  let κ := (canonicalSpare j f₁).comap (fun x : X=>(x,w.1)) (measurable_id.prodMk measurable_const)
  let J := sidePotential (prior C) (R₀^2) (lift c).adjoint w.1
  let jC := V0808GainStaticCurvature.potential_C2 C rpos (lift c).adjoint w.1
  let A₀ := positionOffset j w.1 f₁ (sideTotal j w.1 f₁) J
  let β := upperGain C H (uniform ζ θ) s p
  let U := upperPositionScore (relativeJointLog κ A₀ β) w.2.1 w.2.2
  let F := intoN (fixedMultiplier E (radius C) w.1 (test (H ▸ ζ : Reduction C.p (h+1)) s))
  let V₁ := weightedScore (κ w.2.1) (hNRoot J jC (fun _=>ContinuousLinearMap.id ℝ X) w.2.1) β w.2.2
  let V₂ := weightedScore (κ w.2.1) (hNRoot J jC F w.2.1) β w.2.2
  ENNReal.ofReal (‖U‖^2)+ENNReal.ofReal (‖V₁‖^2)+
    (ENNReal.ofReal (‖U‖^2)+ENNReal.ofReal (‖V₂‖^2))

/-- Literal same-side upper readback. The B2 term is the original charged
derivative at held side and frozen momentum; the remaining weighted terms
are bounded by the two copies of the same heat reference curvature. -/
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
    pairCost C H E c ζ θ f₁ s p w ≤
      2*ENNReal.ofReal (‖upper C H E c ζθ k s p y‖^2)+
      (2*ENNReal.ofReal C.a)*ENNReal.ofReal (‖observedMark (k p) p b E y‖^2)+
      window C H E ζ θ k 1 s p y := by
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
  have hCurv : cov≤C.a*‖z‖^2 := by
    have hGeom := V0808GainStaticCurvature.scaled_le C rpos rle D w.1 w.1 rfl
      w.2.1 z (spare C ζθ s p) (spare_sq_le C ζθ s hp)
    refine hGeom.trans ?_
    let x := w.2.1+D w.1
    have hd := ((root C R₀ rpos x).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ((root_geometry C rpos rle).2.1 x) (norm_nonneg _))
    simpa only [mul_pow,Real.sq_sqrt C.pars.1.le] using pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hCurv' : ENNReal.ofReal cov≤ENNReal.ofReal C.a*ENNReal.ofReal (‖z‖^2) := by
    rw [←ENNReal.ofReal_mul C.pars.1.le]
    exact ENNReal.ofReal_le_ofReal hCurv
  calc
    _ = U₂+ENNReal.ofReal cov+(U₂+(ENNReal.ofReal cov+B₂)) := by
      change ENNReal.ofReal (‖upperPositionScore (relativeJointLog κ A₀ β) w.2.1 w.2.2‖^2)+
        ENNReal.ofReal (‖V₁‖^2)+(ENNReal.ofReal (‖upperPositionScore (relativeJointLog κ A₀ β) w.2.1 w.2.2‖^2)+
          ENNReal.ofReal (‖V₂‖^2))=_
      rw [hU,hV₁,hV₂]
    _ ≤ U₂+(ENNReal.ofReal C.a*ENNReal.ofReal (‖z‖^2))+
        (U₂+(ENNReal.ofReal C.a*ENNReal.ofReal (‖z‖^2)+B₂)) :=
      add_le_add (add_le_add le_rfl hCurv') (add_le_add le_rfl (add_le_add hCurv' le_rfl))
    _ = _ := by
      change _=2*U₂+(2*ENNReal.ofReal C.a)*ENNReal.ofReal (‖z‖^2)+B₂
      simp only [two_mul,add_mul]
      ac_rfl

/-- At each genuine finite precision, the original observed chart
disintegrates into the same high composition-product for both upper
frames. This bound pays both whole upper scores on that single law:
the literal old Fisher, the paid position defect, original phase
excess, and the exact B2 window (not a new estimator). -/
theorem actual (C : Data d) (H : C.H=h+1)
    (E : S C≃S C) (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1) {s : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    let ζθ := uniform ζ θ
    let η := physicalCoeffs (H ▸ ζθ : Reduction C.p (h+1)) s
    let j := Fin.last (physicalCount C.p h+size C.p h)
    let FI := ENNReal.ofReal
      (canonicalFisher C.frame h ξ (potential C) (step+1) (pastLengths (step+1) history))
    let gap := Data.excess Λ (heatLaw (prior C) 1)
    ∃ (f₁ : S C→ℝ) (ν : Measure (S C)),
      (V0808GainNativeSplitOrigin.unitRaw (Λ.map Prod.swap) η).map E=
        RelativeDeBruijn.densityLaw (vol d (M C.p h)) f₁ ∧ TameRatio f₁ 1 ∧
      ∃ (hν : IsProbabilityMeasure ν)
        (hQ : IsMarkovKernel (canonicalSpare j f₁)),
      letI := hν
      letI := hQ
      let R := retainedSwap ν
      letI := retainedSwap_prob ν
      let Q := sideSpareKernel (canonicalSpare j f₁)
      letI := sideSpareKernel_markov (canonicalSpare j f₁)
      ∀p≥10,
        let β := upperGain C H ζθ s p
        let Γ := observed Λ ζθ s p H E
        let hi := R.fst ⊗ₘ (R.condKernel ⊗ₖ observeKernel Q β)
        let W := window C H E ζ θ k 1 s p
        Γ.map (side ∘ split j)=hi ∧
        (∫⁻w,pairCost C H E c ζ θ f₁ s p w ∂hi) ≤
          4*(FI+(∫⁻y,charge C H E c ζθ k s p y ∂Γ))+
          (2*ENNReal.ofReal C.a)*(ENNReal.ofReal (3*p)*gap)+(∫⁻y,W y ∂Γ) := by
  intro Λ ℓ P k ζθ η j FI gap
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let ρ := Λ.map Prod.swap
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let D := (lift (d:=d) c).adjoint
  have hc : c=starCoeff C.p h := hStar.choose_spec.2.1
  have hD (u : X) : D (atom j u).2=0 := by
    change (lift c).adjoint (atom j u).2=0
    rw [hc,V0808GainStarPreshearPayoff.adjoint,peek_atom,ite_eq_right (not_spare none),smul_zero]
  have hS : ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      (∀y,peek j (E y)=peek j y) ∧ (∀y u,E (y+atom j u)=E y+atom j u) := by
    obtain ⟨E₀,rfl,_,hF,hI,_⟩ := hStar
    obtain ⟨h₁,h₂,_,h₃,h₄⟩ := VisitTerminalFullArrayPack.actual E₀ hF hI
    exact ⟨h₁,h₂,h₃,h₄⟩
  have hE : PricedThird E ∧ Priced E.symm := by
    obtain ⟨E₀,rfl,_,_,_,hRows⟩ := hStar
    exact V0808GainEndpointPricedNative.actual C E₀
      (fun a b z=>⟨(hRows a b z).1,(hRows a b z).2.1,(hRows a b z).2.2.2⟩)
  let M₁ := V0808GainNativeSplitOrigin.Split.lawSource id η E ρ (stdGaussian (A C))
  let : IsProbabilityMeasure M₁ := V0808GainNativeSplitOrigin.Split.lawSource_prob
    id measurable_id η E hS.1.continuous ρ (stdGaussian (A C))
  obtain ⟨hm,hm',f₁,hUnit,hF₁,hT₁,hQ,hν,_hPrior,hFinite⟩ :=
    V0808GainNativeCanonicalSplit.actual C.frame h hξ history step C.p1 ζθ H hs E
      hS.1 hS.2.1 hE.1.price hE.2 hS.2.2.1 hS.2.2.2
  let ν := M₁.fst
  let : IsProbabilityMeasure ν := inferInstance
  have hQ₁ : IsMarkovKernel (canonicalSpare j f₁) := hQ
  let : IsMarkovKernel (canonicalSpare j f₁) := hQ₁
  refine ⟨f₁,ν,hUnit,hT₁,inferInstance,hQ₁,?_⟩
  intro R Q p hp β Γ hi W
  let b := column (H ▸ ζθ : Reduction C.p (h+1)) s p
  let f := obs E (raw (k p) b)
  let Z := fun y=>observedMark (k p) p b E y
  let S₂ := fun y=>ENNReal.ofReal (‖Z y‖^2)
  let U₂ := fun y=>ENNReal.ofReal (‖upper C H E c ζθ k s p y‖^2)
  obtain ⟨hΓ,hF,hT,hNative⟩ := hFinite p hp
  have hSide : Γ.map (side ∘ split j)=hi := by
    have hΓ' : Γ=densityLaw (vol d (M C.p h)) f := hΓ
    have hNative' : (densityLaw (vol d (M C.p h)) f).map (split j)=
        ν ⊗ₘ observeKernel (canonicalSpare j f₁) β := hNative
    calc
      _=(Γ.map (split j)).map side :=
        (Measure.map_map side_measurable (split_cont j).measurable).symm
      _=(ν ⊗ₘ observeKernel (canonicalSpare j f₁) β).map side :=
        congrArg (Measure.map side) ((congrArg (Measure.map (split j)) hΓ').trans hNative')
      _=hi := V0808GainConditionalHaar.SideObservation.side ν (canonicalSpare j f₁) β
  have hβsq : β^2<1 := by
    have h := (VisitSparePrecisionSpeed.spare_observation_bounds hm hm' hp).2.2.1
    change 1/(2*p)≤1-β^2 at h
    have hpos : 0<1/(2*p) := by positivity
    linarith only [h,hpos]
  have hβ : precisionGain p≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  obtain ⟨hk,hK,hLaw⟩ := (V0808CanonicalOldLikelihood.actual C.frame h hξ history step).2 p hp
  have hPt (y : S C) :
      pairCost C H E c ζ θ f₁ s p (side (split j y)) ≤
        2*U₂ y+(2*ENNReal.ofReal C.a)*S₂ y+W y := by
    let w := side (split j y)
    have ha : readBlock j w.1=0 := by
      change peek j (erase j y)=0
      unfold erase
      rw [map_sub,peek_atom,ite_eq_left rfl,sub_self]
    obtain ⟨hRead,hMom⟩ := V0808GainExactUpperSide.actual ν j f₁ hT₁ hν E hS.1 hS.2.1
      hS.2.2.1 hS.2.2.2 (k p) hk hK b hT hβsq hβ hNative (prior C)
      (sq_pos_of_pos rpos) D hD w.1 ha
    exact point C H E hS.1 hS.2.1 c hStar ζ θ f₁ k hs hp y hT hRead (hMom w.2)
  let T := fun y=>rawRead b (E.symm y)
  have hTm : Measurable T := (rawRead_meas b).comp hS.2.1.continuous.measurable
  have hMap : Γ.map T=momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2)) :=
    V0808GainRawHighPosition.original_map C H Λ ζθ hs hp E hS.1.continuous hS.2.1.continuous
  let v := fun x : X×X=>ENNReal.ofReal (‖score (k p) p x‖^2)
  have hvm : Measurable v := ((continuous_score (k p) hk hK p).norm.pow 2).measurable.ennreal_ofReal
  have hS₂ : S₂=v ∘ T := by
    funext y
    change ENNReal.ofReal (‖(InnerProductSpace.toDual ℝ X).symm (score (k p) p (T y))‖^2)=
      ENNReal.ofReal (‖score (k p) p (T y)‖^2)
    rw [LinearIsometryEquiv.norm_map]
  have hSM : Measurable S₂ := by
    rw [hS₂]
    exact hvm.comp hTm
  have hSPaid : (∫⁻y,S₂ y ∂Γ)≤ENNReal.ofReal (3*p)*gap := by
    let ν₀ := heatLaw (prior C) 1
    let : IsProbabilityMeasure ν₀ := isProbabilityMeasure_heatLaw (prior C) 1
    rw [hS₂,show ∫⁻y,(v ∘ T) y ∂Γ=∫⁻x,v x ∂Γ.map T from (lintegral_map hvm hTm).symm,hMap]
    exact phase_energy Λ ν₀ (V0808GainOldEntropy.actual C.frame h hξ history step (prior C))
      hp (k p) hk hK hLaw
  have hWM : Measurable W := by
    let v₀ := test (H ▸ ζ : Reduction C.p (h+1)) s
    have heq : W=V0808GainB2IntegratedGeometry.cost (VisitActualMatrixAdjoint.std (I:=Fin d))
        E (radius C) v₀ b (k p) 1 (spare C ζθ s p) p :=
      funext (V0808GainNativeWindowB2Charge.window_eq C H E hS.1 hS.2.1 hS.2.2.2 ζ θ k 1 s p)
    rw [heq]
    exact V0808GainB2IntegratedGeometry.measurable_cost _ E
      (hS.1.of_le (by norm_num)) (hS.2.1.of_le (by norm_num)) (radius C) v₀ b (k p) hk hK
      1 (spare C ζθ s p) p
  have hUPaid : (∫⁻y,U₂ y ∂Γ)≤2*(FI+(∫⁻y,charge C H E c ζθ k s p y ∂Γ)) :=
    V0808GainStarUpperPositionFull.actual C H E c hStar hξ history step ζθ hs hp
  refine ⟨hSide,?_⟩
  calc
    _ ≤ ∫⁻y,pairCost C H E c ζ θ f₁ s p (side (split j y)) ∂Γ := by
      rw [←hSide]
      exact lintegral_map_le _ (side_measurable.comp (split_cont j).measurable).aemeasurable
    _ ≤ ∫⁻y,2*U₂ y+(2*ENNReal.ofReal C.a)*S₂ y+W y ∂Γ := lintegral_mono hPt
    _ = 2*(∫⁻y,U₂ y ∂Γ)+(2*ENNReal.ofReal C.a)*(∫⁻y,S₂ y ∂Γ)+(∫⁻y,W y ∂Γ) := by
      have hA : AEMeasurable (fun y=>(2*ENNReal.ofReal C.a)*S₂ y) Γ :=
        measurable_const.mul hSM |>.aemeasurable
      rw [lintegral_add_right' _ hWM.aemeasurable,lintegral_add_right' _ hA,
        lintegral_const_mul' 2 _ (by norm_num),
        lintegral_const_mul'' (2*ENNReal.ofReal C.a) hSM.aemeasurable]
    _ ≤ 2*(2*(FI+(∫⁻y,charge C H E c ζθ k s p y ∂Γ)))+
        (2*ENNReal.ofReal C.a)*(ENNReal.ofReal (3*p)*gap)+(∫⁻y,W y ∂Γ) :=
      add_le_add (add_le_add (mul_le_mul' le_rfl hUPaid) (mul_le_mul' le_rfl hSPaid)) le_rfl
    _ = _ := by rw [←mul_assoc,show (2:ℝ≥0∞)*2=4 by norm_num]

end
end ColdStartV13.V0808GainStarUpperPair
#assert_standard_axioms ColdStartV13.V0808GainStarUpperPair.point
#assert_standard_axioms ColdStartV13.V0808GainStarUpperPair.actual
#print axioms ColdStartV13.V0808GainStarUpperPair.actual
