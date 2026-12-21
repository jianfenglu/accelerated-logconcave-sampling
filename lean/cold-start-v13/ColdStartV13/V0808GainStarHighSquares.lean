import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarPhysicalPay
import ColdStartV13.V0808GainStarUpperPair
import ColdStartV13.V0808BorelSpatialJets

/-! Read the four original high score squares as measurable fields and
spend the actual joint upper-pair budget once. The two positions are
identical, but both original weighted terms are retained. -/
namespace ColdStartV13.V0808GainStarHighSquares
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek peek_atom)
open VisitNativeBracketNormalization (fibreMap)
open VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitActualAngularMixed (arrayJac)
open VisitFiniteGaussianProjection (TameRatio)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open VisitMomentumRegression (absoluteGain physical_noise_lower)
open VisitPositionMixedScore (posScore momScore posScore_eq_gradient)
open VisitPositionAugmentedHessian (hNRoot hNRoot_budget hNPos_form)
open VisitPositionHessianRoot (hessianRoot_adjoint hessianRoot_inner)
open VisitActualMatrixAdjoint (std)
open VisitClockCurvatureInput (weighted_momScore_eq)
open VisitGeneralSideFrame (Frame)
open V0808InitialSideFrame (gain)
open V0808GainPhysicalSplitMap (split split_cont)
open V0808GainPhysicalSplitHaar (retainedBase spareDensity)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.NativeConditional (sideTotal sideTotal_pos)
open V0808GainConditionalHaar.SideReference (rejoin_measurable)
open V0808GainConditionalHaar.SideMap (side side_measurable)
open V0808GainConditionalHaar.SideObservation (observeKernel)
open V0808GainUpperSideThinLog (sidePotential sidePotential_C2 conditionalLog)
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarCanonicalRows (rowPair)
open V0808GainStarUpperPair (pairCost)
open private upperGain from ColdStartV13.V0808GainStarUpperPair
open V0808UniformGainColumn (scaledReduction)
open V0808GainUniformPhysicalTangent (uniform test)
open V0808PaidGainHessian (prior)
open V0808GainNativeHighCostSplit (fixedMultiplier fixedMultiplier_smooth)
open V0808GainStarPhysicalPay (diag)
open VisitNativeAugmentedTest (intoN)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open RelativeDeBruijn (densityLaw)
open ComparisonPhysicalDraws (readBlock)
open scoped ContDiff ENNReal Gradient RealInnerProductSpace BigOperators ProbabilityTheory MeasureTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "j" C:max => Fin.last (physicalCount (Data.p C) h+size (Data.p C) h)
local notation "r" => Real.sqrt (3/4:ℝ)

private theorem integrable_budget {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (f : Θ→ℝ) (hm : AEStronglyMeasurable f μ) (h₀ : ∀ᵐ w ∂μ,0≤f w)
    {B : ℝ≥0∞} (hB : B<⊤) (hPay : (∫⁻ w,ENNReal.ofReal (f w) ∂μ)≤B) : Integrable f μ :=
  ⟨hm,(hasFiniteIntegral_iff_ofReal h₀).2 (hPay.trans_lt hB)⟩

set_option maxHeartbeats 3000000 in
/-- This consumes exactly the same Sum of Squares returned by the
native positive upper provider; no conditional high bound is needed. -/
theorem actual (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hRead : ∀y,peek (j C) (E y)=peek (j C) y)
    (hShift : ∀y u,E (y+atom (j C) u)=E y+atom (j C) u)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
    {s a v : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v)
    (k : ℝ→Joint X→ℝ) (hk : ContDiff ℝ 2 (k v)) (hK : ∀z,0<k v z)
    (f₁ : S C→ℝ) (hf₁ : TameRatio f₁ 1) [IsMarkovKernel (canonicalSpare (j C) f₁)]
    (ν : Measure (S C)) [IsProbabilityMeasure ν]
    (hν : ν=(retainedBase (j C)).withDensity (V0808GainSameLawFibre.mass volume (spareDensity (j C) f₁)))
    (Γ : Measure (S C)) {B : ℝ≥0∞} (hB : B<⊤) :
    let ζorig : Reduction C.p C.H := H.symm ▸ ζ
    let ζθ := scaledReduction ζ θ
    let m := ∑i,(physicalCoeffs ζθ s i)^2
    let f := obs E (raw (k v) (column ζθ s v))
    let μ := Γ.map (side ∘ split (j C))
    let rows := rowPair C E c ζ θ s a v k f₁ ν
    let A₁ := fun w : A C×Y=>‖(rows w.1).1.pos v w.2‖^2
    let A₂ := fun w : A C×Y=>‖(rows w.1).2.pos v w.2‖^2
    let B₁ := fun w : A C×Y=>‖(rows w.1).1.weighted v w.2‖^2
    let B₂ := fun w : A C×Y=>‖(rows w.1).2.weighted v w.2‖^2
    TameRatio f 1 →
    (densityLaw (vol d (M C.p h)) f).map (split (j C))=
       ν ⊗ₘ observeKernel (canonicalSpare (j C) f₁) (absoluteGain m v) →
    (∫⁻w,pairCost C H E c ζorig θ f₁ s v w ∂μ)≤B →
    Integrable A₁ μ ∧ Integrable A₂ μ ∧ Integrable B₁ μ ∧ Integrable B₂ μ ∧
    (∫ w,(A₁ w+B₁ w)+(A₂ w+B₂ w) ∂μ)≤B.toReal := by
  intro ζorig ζθ m f μ rows A₁ A₂ B₁ B₂ hTf hNative hPay
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let D := (lift (d:=d) c).adjoint
  let J := sidePotential (prior C) (r^2) D
  let b := column ζθ s v
  let L := fun w=>conditionalLog (prior C) (r^2) D (j C) w f (sideTotal (j C) w f)
  let R := (diag (h:=h) C).toContinuousLinearMap
  let N := fun w=>intoN (fixedMultiplier E R w (test ζ s))
  have hr : 0<r := Real.sqrt_pos.mpr (by norm_num)
  have hr₁ : r≤1 := Real.sqrt_le_one.mpr (by norm_num)
  have hD : ∀u,D (atom (j C) u).2=0 := by
    intro u
    change (lift c).adjoint (atom (j C) u).2=0
    have hc : c=V0808GainStarPreshearPayoff.starCoeff C.p h := hStar.choose_spec.2.1
    rw [hc,V0808GainStarPreshearPayoff.adjoint,peek_atom,
      ite_eq_right (not_spare none),smul_zero]
  have hm : 0≤m := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hm' : m≤1/128 := by
    change VisitCoefficientPhysicalPath.mass (physicalCoeffs ζθ s)≤_
    rw [physical_mass]
    exact (VisitCoefficientPhysicalPath.retained_mass C.p1 ζθ s).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (by norm_num : 0≤(2:ℝ))).trans (by norm_num))
  have hGain : (absoluteGain m v)^2<1 := by
    have hh := physical_noise_lower hm hm' hv
    change 1/(2*v)≤1-(absoluteGain m v)^2 at hh
    linarith only [hh,(by positivity : 0<1/(2*v))]
  have hβ : precisionGain v≠0 := (Real.sqrt_pos.mpr (div_pos (by linarith : 0<v) (by linarith : 0<1+v))).ne'
  have hJ (w : A C) : ContDiff ℝ 2 (J w) := sidePotential_C2 (prior C) (sq_pos_of_pos hr) D w
  have hPSD (w : A C) (x z : X) : 0≤fderiv ℝ (fderiv ℝ (J w)) x z z :=
    V0808GainStaticCurvature.potential_psd C hr hr₁ D w x z
  have hf := hTf
  obtain ⟨hF,F₀,A₀,b₀,_,_,hF₀,hA₀,hb₀,_,_,hu,hl,_⟩ := hf
  have hp (y : S C) : 0<f y := (mul_pos hA₀ (Real.exp_pos _)).trans_le (hl y)
  have hTot (w : A C) : 0<sideTotal (j C) w f := sideTotal_pos (j C) w f hF.continuous hp hF₀ hb₀ hu
  have cTot : Continuous (fun w=>sideTotal (j C) w f) :=
    V0808GainExactUpperSide.ContinuousMass.mass (j C) f hF.continuous hp hF₀ hb₀ hu
  have cJ : Continuous (Function.uncurry J) := by
    change Continuous (fun z : A C×X=>-Real.log (HeatEquation.density (prior C) (r^2) (z.2+D z.1)))
    let hc := (HeatEquation.gaussian_density_contDiff_pos (prior C) (sq_pos_of_pos hr))
    let ca := continuous_snd.add (D.continuous.comp continuous_fst)
    exact ((hc.1.continuous.comp ca).log (fun _=>(hc.2 _).ne')).neg
  have cL (w : A C) : ContDiff ℝ 1 (L w) := by
    have hR : ContDiff ℝ 2 (fibreMap (j C) w : Y→S C) := by
      unfold fibreMap
      exact (contDiff_fst.prodMk contDiff_const).add ((atom (j C)).contDiff.comp contDiff_snd)
    have hG : ContDiff ℝ 2 (fun y : Y=>Real.exp (-J w y.1)*stdDensity y.2) :=
      ((Real.contDiff_exp.comp ((hJ w).comp contDiff_fst).neg).mul (stdDensity_contDiff.comp contDiff_snd))
    exact (((hF.comp (hR.of_le (by norm_num))).div_const _).div (hG.of_le (by norm_num))
      (fun y=>(mul_pos (Real.exp_pos _) (stdDensity_pos _)).ne')).log
      (fun y=>(div_pos (div_pos (hp _) (hTot _)) (mul_pos (Real.exp_pos _) (stdDensity_pos _))).ne')
  have mL : Measurable (Function.uncurry L) := by
    change Measurable (fun w : A C×Y=>Real.log ((f (fibreMap (j C) w.1 w.2)/sideTotal (j C) w.1 f)/
      (Real.exp (-J w.1 w.2.1)*stdDensity w.2.2)))
    exact (((hF.continuous.measurable.comp (rejoin_measurable (j C))).div (cTot.measurable.comp measurable_fst)).div
      ((Real.measurable_exp.comp ((cJ.measurable.comp (measurable_fst.prodMk measurable_snd.fst)).neg)).mul
        (stdDensity_contDiff.continuous.measurable.comp measurable_snd.snd))).log
  let : MeasurableSpace (Y→L[ℝ]ℝ) := borel _
  let : BorelSpace (Y→L[ℝ]ℝ) := ⟨rfl⟩
  let Qpos := fun z : A C×Y=>posScore (L z.1) z.2
  let Qmom := fun z : A C×Y=>momScore (L z.1) z.2
  have hmL := V0808BorelSpatialJets.fderiv_joint L mL (fun w=>(cL w).differentiable (by norm_num))
  have mp : Measurable Qpos :=
    (VisitPositionMixedScore.siteGradient VisitRelativeScoreSlots.left :
      (Y→L[ℝ]ℝ)→L[ℝ]X).continuous.measurable.comp hmL
  have mm : Measurable Qmom :=
    (VisitPositionMixedScore.siteGradient VisitRelativeScoreSlots.right :
      (Y→L[ℝ]ℝ)→L[ℝ]X).continuous.measurable.comp hmL
  -- The native static term is the actual Hessian quadratic, with no
  -- unknown dependence of the square-root choice on the held side.
  let W := fun z : A C×Y=>fderiv ℝ (fderiv ℝ (J z.1)) z.2.1 (Qmom z) (Qmom z)
  let J₀ := GaussianConvolution.smoothedPotential (prior C) r
  have hJ₀ : ContDiff ℝ 2 J₀ := GaussianConvolution.smoothedPotential_contDiff (prior C) hr
  have mW : Measurable W := by
    have hEq : W=fun z : A C×Y=>fderiv ℝ (fderiv ℝ J₀) (z.2.1+D z.1) (Qmom z) (Qmom z) := by
      funext z
      exact V0808GainStaticCurvature.potential_hessian C r D z.1 z.2.1 _ _
    rw [hEq]
    let c := fun z : A C×Y=>z.2.1+D z.1
    have mc : Measurable c := measurable_snd.fst.add (D.continuous.measurable.comp measurable_fst)
    have mD := ((hJ₀.fderiv_right (m:=1) (by norm_num)).continuous_fderiv one_ne_zero).measurable.comp mc
    have e₁ : Continuous (fun z : (X→L[ℝ](X→L[ℝ]ℝ))×X=>z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    have e₂ : Continuous (fun z : (X→L[ℝ]ℝ)×X=>z.1 z.2) := continuous_fst.clm_apply continuous_snd
    exact e₂.measurable.comp ((e₁.measurable.comp (mD.prodMk mm)).prodMk mm)
  -- The measurable B2 term differentiates in x, holding both the
  -- erased side and the original normalized momentum fixed.
  let AFun := fun t : A C×X=>fun x=>fixedMultiplier E R t.1 (test ζ s) x t.2
  have cAF (t : A C×X) : Differentiable ℝ (AFun t) :=
    ((fixedMultiplier_smooth E hE hI R t.1 (test ζ s)).clm_apply contDiff_const).differentiable (by norm_num)
  let ext := ((compL ℝ (A C) (S C) (A C)) (snd ℝ X (A C))).comp
    ((compL ℝ (A C) (S C) (S C)).flip (inr ℝ X (A C)))
  have cAJ : Continuous (arrayJac E) := ext.continuous.comp (hE.continuous_fderiv (by norm_num))
  have mAF : Measurable AFun.uncurry := by
    change Measurable (fun t : (A C×X)×X=>R ((arrayJac E (E.symm (t.2,t.1.1))-ContinuousLinearMap.id ℝ (A C))
      (lift (test ζ s) t.1.2)))
    exact (R.continuous.comp (((cAJ.comp (hI.continuous.comp (continuous_snd.prodMk continuous_fst.fst))).sub
      continuous_const).clm_apply ((lift (test ζ s)).continuous.comp continuous_fst.snd))).measurable
  let : MeasurableSpace (X→L[ℝ]A C) := borel _
  let : BorelSpace (X→L[ℝ]A C) := ⟨rfl⟩
  have mAF' := V0808BorelSpatialJets.fderiv_joint AFun mAF cAF
  let K₀ := fun z : A C×Y=>VisitGramGeometry.hsSq (std (I:=Fin d))
    (fderiv ℝ (AFun (z.1,Qmom z)) z.2.1)
  have mK₀ : Measurable K₀ := by
    have mRead : Measurable (fun z : A C×Y=>((z.1,Qmom z),z.2.1)) :=
      (measurable_fst.prodMk mm).prodMk measurable_snd.fst
    unfold K₀ VisitGramGeometry.hsSq
    exact Finset.measurable_sum _ (fun i _=>(((ContinuousLinearMap.apply ℝ (A C) (std i)).continuous.measurable.comp
      (mAF'.comp mRead)).norm.pow_const 2))
  have hErased : ∀ᵐ w ∂μ,readBlock (j C) w.1=0 := by
    unfold μ
    have hm₀ : MeasurableSet {w : A C×Y | readBlock (j C) w.1=0} :=
      measurableSet_eq_fun ((readBlock (j C)).continuous.measurable.comp measurable_fst) measurable_const
    apply (ae_map_iff (side_measurable.comp (split_cont (j C)).measurable).aemeasurable hm₀).2
    apply ae_of_all
    intro y
    change peek (j C) (V0808GainPhysicalSplitMap.erase (j C) y)=0
    rw [V0808GainPhysicalSplitMap.erase,map_sub,peek_atom,ite_eq_left rfl,sub_self]
  have hSame : ∀ᵐ w ∂μ,A₁ w=‖Qpos w‖^2 ∧ A₂ w=‖Qpos w‖^2 ∧ B₁ w=W w ∧ B₂ w=W w+K₀ w := by
    filter_upwards [hErased] with w hw
    obtain ⟨hU,_⟩ := V0808GainExactUpperSide.actual ν (j C) f₁ hf₁ hν E hE hI hRead hShift
      (k v) hk hK b hTf hGain hβ hNative (prior C) (sq_pos_of_pos hr) D hD w.1 hw
    have e₁ : Function.uncurry ((rows w.1).1.upper v)=L w.1 := by
      let κ := (canonicalSpare (j C) f₁).comap (fun x : X=>(x,w.1)) (measurable_id.prodMk measurable_const)
      change Function.uncurry (relativeJointLog κ
        (positionOffset (j C) w.1 f₁ (sideTotal (j C) w.1 f₁) (J w.1)) (gain m v))=_
      rw [gain,max_eq_right hv]
      exact hU
    have e₂ : Function.uncurry ((rows w.1).2.upper v)=L w.1 := e₁
    have hD₁ : DifferentiableAt ℝ (Function.uncurry ((rows w.1).1.upper v)) w.2 :=
      e₁.symm ▸ (cL w.1).differentiable (by norm_num) w.2
    have hD₂ : DifferentiableAt ℝ (Function.uncurry ((rows w.1).2.upper v)) w.2 :=
      e₂.symm ▸ (cL w.1).differentiable (by norm_num) w.2
    have ePos₁ : (rows w.1).1.pos v w.2=Qpos w := by
      exact (posScore_eq_gradient _ _ hD₁).symm.trans (congrArg (fun L₀=>posScore L₀ w.2) e₁)
    have ePos₂ : (rows w.1).2.pos v w.2=Qpos w := by
      exact (posScore_eq_gradient _ _ hD₂).symm.trans (congrArg (fun L₀=>posScore L₀ w.2) e₂)
    let F₁ := (rows w.1).1
    let F₂ := (rows w.1).2
    have eW₁ := (weighted_momScore_eq F₁.κ F₁.A (F₁.gain v) (hNRoot F₁.J F₁.J2 F₁.N) w.2 hD₁).symm
    have eW₂ := (weighted_momScore_eq F₂.κ F₂.A (F₂.gain v) (hNRoot F₂.J F₂.J2 F₂.N) w.2 hD₂).symm
    change F₁.weighted v w.2=hNRoot F₁.J F₁.J2 F₁.N w.2.1
      (momScore (Function.uncurry (F₁.upper v)) w.2) at eW₁
    change F₂.weighted v w.2=hNRoot F₂.J F₂.J2 F₂.N w.2.1
      (momScore (Function.uncurry (F₂.upper v)) w.2) at eW₂
    have eF₁ : Function.uncurry (F₁.upper v)=L w.1 := e₁
    have eF₂ : Function.uncurry (F₂.upper v)=L w.1 := e₂
    rw [eF₁] at eW₁
    rw [eF₂] at eW₂
    have hH := hessianRoot_inner (J w.1) (hJ w.1) (hPSD w.1) w.2.1 (Qmom w) (Qmom w)
    rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at hH
    refine ⟨congrArg (fun x : X=>‖x‖^2) ePos₁,congrArg (fun x : X=>‖x‖^2) ePos₂,?_,?_⟩
    · change ‖F₁.weighted v w.2‖^2=_
      rw [eW₁]
      change ‖hNRoot (J w.1) (hJ w.1) (fun _=>ContinuousLinearMap.id ℝ X) w.2.1 (Qmom w)‖^2=_
      rw [hNRoot_budget _ _ (hPSD w.1),hH]
      simp [W]
    · change ‖F₂.weighted v w.2‖^2=_
      rw [eW₂]
      change ‖hNRoot (J w.1) (hJ w.1) (N w.1) w.2.1 (Qmom w)‖^2=_
      rw [show N w.1=intoN (fixedMultiplier E R w.1 (test ζ s)) from rfl,
        VisitNativeAugmentedTest.tested_budget _ _ (hPSD w.1) _ _ _
          ((fixedMultiplier_smooth E hE hI R w.1 (test ζ s)).differentiable (by norm_num) _),hH]
  have iA₁ : AEStronglyMeasurable A₁ μ := (mp.norm.pow_const 2).aestronglyMeasurable.congr
    (hSame.mono (fun _ e=>e.1.symm))
  have iA₂ : AEStronglyMeasurable A₂ μ := (mp.norm.pow_const 2).aestronglyMeasurable.congr
    (hSame.mono (fun _ e=>e.2.1.symm))
  have iB₁ : AEStronglyMeasurable B₁ μ := mW.aestronglyMeasurable.congr
    (hSame.mono (fun _ e=>e.2.2.1.symm))
  have iB₂ : AEStronglyMeasurable B₂ μ := (mW.add mK₀).aestronglyMeasurable.congr
    (hSame.mono (fun _ e=>e.2.2.2.symm))
  have hCast : (H ▸ uniform ζorig θ : Reduction C.p (h+1))=ζθ := by
    change (H ▸ uniform (H.symm ▸ ζ : Reduction C.p C.H) θ : Reduction C.p (h+1))=ζθ
    rw [V0808GainStarHeightCast.uniform_eq H ζ θ]
    exact V0808GainStarHeightCast.round H ζθ
  have hζ : (H ▸ ζorig : Reduction C.p (h+1))=ζ := V0808GainStarHeightCast.round H ζ
  have hSum (w : A C×Y) : ENNReal.ofReal ((A₁ w+B₁ w)+(A₂ w+B₂ w))=
      pairCost C H E c ζorig θ f₁ s v w := by
    rw [ENNReal.ofReal_add (by dsimp only [A₁,B₁]; positivity) (by dsimp only [A₂,B₂]; positivity),
      ENNReal.ofReal_add (by dsimp only [A₁]; positivity) (by dsimp only [B₁]; positivity),
      ENNReal.ofReal_add (by dsimp only [A₂]; positivity) (by dsimp only [B₂]; positivity)]
    unfold pairCost upperGain
    dsimp only
    rw [hCast,hζ]
    unfold A₁ A₂ B₁ B₂ rows rowPair V0808GainSameSideRegular.frame Frame.pos Frame.upper Frame.weighted
    dsimp only
    rw [gain,max_eq_right hv]
    rfl
  have hTot : (∫⁻w,ENNReal.ofReal ((A₁ w+B₁ w)+(A₂ w+B₂ w)) ∂μ)≤B := by
    simp_rw [hSum]
    exact hPay
  have mk₁ (w : A C×Y) : 0≤A₁ w := sq_nonneg _
  have mk₂ (w : A C×Y) : 0≤A₂ w := sq_nonneg _
  have ml₁ (w : A C×Y) : 0≤B₁ w := sq_nonneg _
  have ml₂ (w : A C×Y) : 0≤B₂ w := sq_nonneg _
  have hOne (g : A C×Y→ℝ) (hg : AEStronglyMeasurable g μ) (hg₀ : ∀w,0≤g w)
      (hLe : ∀w,g w≤(A₁ w+B₁ w)+(A₂ w+B₂ w)) : Integrable g μ :=
    integrable_budget μ g hg (ae_of_all _ hg₀) hB
      ((lintegral_mono (fun w=>ENNReal.ofReal_le_ofReal (hLe w))).trans hTot)
  have hp₁ := hOne A₁ iA₁ mk₁ (fun w=>by linarith only [mk₂ w,ml₁ w,ml₂ w])
  have hp₂ := hOne A₂ iA₂ mk₂ (fun w=>by linarith only [mk₁ w,ml₁ w,ml₂ w])
  have hw₁ := hOne B₁ iB₁ ml₁ (fun w=>by linarith only [mk₁ w,mk₂ w,ml₂ w])
  have hw₂ := hOne B₂ iB₂ ml₂ (fun w=>by linarith only [mk₁ w,mk₂ w,ml₁ w])
  refine ⟨hp₁,hp₂,hw₁,hw₂,?_⟩
  have h₀ : ∀ᵐ w ∂μ,0≤(A₁ w+B₁ w)+(A₂ w+B₂ w) :=
    ae_of_all _ (fun w=>add_nonneg (add_nonneg (mk₁ w) (ml₁ w)) (add_nonneg (mk₂ w) (ml₂ w)))
  have hOf := ofReal_integral_eq_lintegral_ofReal ((hp₁.add hw₁).add (hp₂.add hw₂)) h₀
  have hTot' : ENNReal.ofReal (∫w,(A₁ w+B₁ w)+(A₂ w+B₂ w) ∂μ)≤B :=
    hOf.le.trans hTot
  have hInt₀ : 0≤(∫w,(A₁ w+B₁ w)+(A₂ w+B₂ w) ∂μ) := integral_nonneg_of_ae h₀
  have hR := ENNReal.toReal_mono hB.ne hTot'
  rwa [ENNReal.toReal_ofReal hInt₀] at hR

end
end ColdStartV13.V0808GainStarHighSquares
#assert_standard_axioms ColdStartV13.V0808GainStarHighSquares.actual
#print axioms ColdStartV13.V0808GainStarHighSquares.actual
