import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarCanonicalRows
import ColdStartV13.V0808GainStarChartBinding
import ColdStartV13.V0806FixedFourthRoutes
import ColdStartV13.VisitPostChartFourthTransport
import ColdStartV13.VisitGainTimeSideLogRead
import ColdStartV13.VisitPositionMixedScore
import ColdStartV13.VisitStackAuxiliaryBPShearDensity

/-! The paired star frames have the same centered high position score.
Price it on the actual selected terminal shear, which preserves the
position derivative on every fixed retained array. -/
namespace ColdStartV13.V0808GainStarPairedFourth
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek peek_atom)
open VisitTerminalAllLabels (slot)
open VisitNativeBracketNormalization (fibreMap)
open VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw raw_jets)
open VisitFiniteGaussianProjection (TameRatio)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open VisitMomentumRegression (absoluteGain physical_noise_lower)
open VisitPositionMixedScore (posScore posScore_eq_gradient)
open VisitGeneralSideFrame (Frame)
open V0808InitialSideFrame (gain)
open V0808GainPhysicalSplitMap (split split_cont)
open V0808GainPhysicalSplitHaar (retainedBase spareDensity)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.NativeConditional (sideTotal sideTotal_pos)
open V0808GainConditionalHaar.SideReference (rejoin rejoin_measurable rejoin_side_split)
open V0808GainConditionalHaar.SideMap (side side_measurable)
open V0808GainConditionalHaar.SideObservation (observeKernel)
open V0808GainUpperSideThinLog (sidePotential sidePotential_C2 conditionalLog)
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarCanonicalRows (rowPair)
open V0808UniformGainColumn (scaledReduction)
open V0808PaidGainHessian (prior)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open RelativeDeBruijn (densityLaw)
open ComparisonPhysicalDraws (readBlock frozenImpulse)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonMomentStep (beforeNoiseLaw)
open V0808CanonicalOldLikelihood (canonical)
open VisitTerminalFullArrayPack (native)
open VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient factor)
open VisitPostChartFourthTransport (absScore fourth)
open private geom from ColdStartV13.V0808GainStarHeldWitness
open scoped ContDiff ENNReal Gradient RealInnerProductSpace BigOperators ProbabilityTheory MeasureTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "r" => Real.sqrt (3/4:ℝ)

section PositionProjection
variable {n : ℕ}
local notation "S" => State d n
local notation "A" => ArraySpace n d

private def absPosition (g : S→ℝ) (y : S) : X :=
  (toDual ℝ X).symm ((absScore g y).comp (inl ℝ X A))

/-- Exact position projection, rather than merely its pointwise
norm bound. In particular it is a single Borel function of rejoin. -/
private theorem atSide (g : S→ℝ) (hg : Differentiable ℝ g) (hgP : ∀y,0<g y)
    (j : Fin n) (a : A) (J : X→ℝ) (hJ : Differentiable ℝ J)
    (L : Y→ℝ) (hL : Differentiable ℝ L) {m : ℝ} (hm : 0<m)
    (hFormula : ∀z,L z=Real.log ((g (fibreMap j a z)/m)/
      (Real.exp (-J z.1)*stdDensity z.2))) (z : Y) :
    posScore L z-gradient J z.1=absPosition g (fibreMap j a z) := by
  let y := fibreMap j a z
  let c := -(Real.log m+Real.log (stdDensity z.2))
  have hFst (x : X) : fibreMap j a (x,z.2)=(x,y.2) := by
    refine Prod.ext ?_ rfl
    change x+(0:X)=x
    exact add_zero _
  have hf : (fun x : X=>L (x,z.2))=fun x=>Real.log (g (x,y.2))+J x+c := by
    funext x
    rw [hFormula,hFst,Real.log_div (div_pos (hgP _) hm).ne'
      (mul_pos (Real.exp_pos _) (stdDensity_pos _)).ne',
      Real.log_div (hgP _).ne' hm.ne',Real.log_mul (Real.exp_pos _).ne'
        (stdDensity_pos _).ne',Real.log_exp]
    dsimp only [c]
    ring
  rw [posScore_eq_gradient L z (hL z),hf]
  have hA : HasFDerivAt (fun x : X=>(x,y.2)) (inl ℝ X A) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const _ _)
  have hy : (z.1,y.2)=y := (hFst z.1).symm
  have hLog : Differentiable ℝ (Real.log ∘ g) := hg.log (fun u=>(hgP u).ne')
  have hLog' := ((hLog (z.1,y.2)).hasFDerivAt.comp z.1 hA).add (hJ z.1).hasFDerivAt
  change (toDual ℝ X).symm (fderiv ℝ (fun x=>Real.log (g (x,y.2))+J x+c) z.1)-
    (toDual ℝ X).symm (fderiv ℝ J z.1)=(toDual ℝ X).symm ((absScore g y).comp (inl ℝ X A))
  have hd : HasFDerivAt (fun x : X=>Real.log (g (x,y.2))+J x+c)
      ((absScore g (z.1,y.2)).comp (inl ℝ X A)+fderiv ℝ J z.1) z.1 :=
    hLog'.add_const c
  let W := (toDual ℝ X).symm
  let U := (absScore g (z.1,y.2)).comp (inl ℝ X A)
  let V := fderiv ℝ J z.1
  change W (fderiv ℝ (fun x : X=>Real.log (g (x,y.2))+J x+c) z.1)-W V=
    W ((absScore g y).comp (inl ℝ X A))
  calc
    _ = W (U+V)-W V := congrArg (fun D : X→L[ℝ]ℝ=>W D-W V) hd.fderiv
    _ = (W U+W V)-W V := congrArg (fun q : X=>q-W V) (map_add W U V)
    _ = W U := add_sub_cancel_right _ _
    _ = _ := congrArg (fun z : S=>W ((absScore g z).comp (inl ℝ X A))) hy

private theorem absPosition_cont (g : S→ℝ) (hg : ContDiff ℝ 2 g) (hgP : ∀y,0<g y) :
    Continuous (absPosition g) := by
  let L := ((toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((compL ℝ X S ℝ).flip (inl ℝ X A))
  change Continuous (L ∘ (absScore g))
  exact L.continuous.comp (((hg.log (fun x=>(hgP x).ne')).fderiv_right (m:=1) (by norm_num))).continuous

private theorem absPosition_le (g : S→ℝ) (y : S) : ‖absPosition g y‖≤‖absScore g y‖ := by
  unfold absPosition
  rw [LinearIsometryEquiv.norm_map]
  let L := inl ℝ X A
  have hL : ‖L‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by simp [L])
  exact ((absScore g y).opNorm_comp_le L).trans ((mul_le_of_le_one_right (absScore g y).opNorm_nonneg hL))

end PositionProjection

private theorem position_translation {n : ℕ} (f g : State d n→ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf₀ : ∀x,0<f x) (hg₀ : ∀x,0<g x)
    (b : ArraySpace n d→Space d)
    (he : ∀y : State d n,g (y.1+b y.2,y.2)=f y) (y : State d n) :
    absPosition f y=absPosition g (y.1+b y.2,y.2) := by
  let x := y.1
  let a := y.2
  let B := inl ℝ X (ArraySpace n d)
  have h₁ : HasFDerivAt (fun z : X=>(z,a)) B x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const _ _)
  have h₂ : HasFDerivAt (fun z : X=>(z+b a,a)) B x :=
    ((hasFDerivAt_id x).add_const _).prodMk (hasFDerivAt_const _ _)
  have hf' : Differentiable ℝ (Real.log ∘ f) := hf.log (fun z=>(hf₀ z).ne')
  have hg' : Differentiable ℝ (Real.log ∘ g) := hg.log (fun z=>(hg₀ z).ne')
  have e : (fun z : X=>Real.log (f (z,a)))=(fun z : X=>Real.log (g (z+b a,a))) :=
    funext (fun z=>congrArg Real.log (he (z,a)).symm)
  have e₁ := ((hf' (x,a)).hasFDerivAt.comp x h₁).fderiv
  have e₂ := ((hg' (x+b a,a)).hasFDerivAt.comp x h₂).fderiv
  exact congrArg (fun T : X→L[ℝ]ℝ=>(toDual ℝ X).symm T)
    (e₁.symm.trans ((congrArg (fun u : X→ℝ=>fderiv ℝ u x) e).trans e₂))

private theorem projection_bill {n : ℕ}
    (μ : Measure (ArraySpace n d×Y)) (Γ : Measure (State d n))
    (T : ArraySpace n d×Y→State d n) (mT : Measurable T) (hT : μ.map T=Γ)
    (g : State d n→ℝ) (hg : ContDiff ℝ 2 g) (hg₀ : ∀y,0<g y)
    (Q : ArraySpace n d×Y→ℝ)
    (hQ : Q=ᵐ[μ] fun w=>‖absPosition g (T w)‖^4)
    {B : ℝ} (hB₀ : 0≤B) (hB : fourth Γ g≤ENNReal.ofReal B) :
    Integrable Q μ ∧ (∫w,Q w ∂μ)≤B := by
  let G := fun y : State d n=>‖absPosition g y‖^4
  have mG : Measurable G := ((absPosition_cont g hg hg₀).norm.pow 4).measurable
  have hFinite : (∫⁻y,ENNReal.ofReal (G y) ∂Γ)≤ENNReal.ofReal B :=
    (lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (absPosition_le g y) 4))).trans hB
  have iG : Integrable G Γ := by
    refine ⟨mG.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have h₀ (y : State d n) : 0≤G y := by unfold G; positivity
    simpa only [Real.norm_of_nonneg (h₀ _)] using hFinite.trans_lt ENNReal.ofReal_lt_top
  have iQ : Integrable Q μ := ((integrable_map_measure mG.aestronglyMeasurable mT.aemeasurable).1
    (hT.symm ▸ iG)).congr hQ.symm
  refine ⟨iQ,?_⟩
  have eq : (∫w,Q w ∂μ)=∫y,G y ∂Γ := by
    rw [integral_congr_ae hQ]
    change (∫w,G (T w) ∂μ)=∫y,G y ∂Γ
    rw [←integral_map mT.aemeasurable mG.aestronglyMeasurable,hT]
  rw [eq]
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFinite
  rw [ENNReal.toReal_ofReal hB₀,←ofReal_integral_eq_lintegral_ofReal iG
    (ae_of_all _ (fun x=>by unfold G; positivity)),
    ENNReal.toReal_ofReal (integral_nonneg (fun x=>by unfold G; positivity))] at hR
  exact hR

set_option maxHeartbeats 3600000 in
theorem universal :
    ∃ K : ℕ,∀ {h d : ℕ} (C : Data d) (H : C.H=h+1) (E : (State d (M C.p h))≃(State d (M C.p h)))
    (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
      {s a v : ℝ}, s∈Icc (0:ℝ) (1/16) → 10≤v →
    ∀ (f₁ : (State d (M C.p h))→ℝ), TameRatio f₁ 1 →
    ∀ [IsMarkovKernel (canonicalSpare ((Fin.last (physicalCount C.p h+size C.p h))) f₁)] (ν : Measure ((State d (M C.p h)))) [IsProbabilityMeasure ν],
    ν=(retainedBase ((Fin.last (physicalCount C.p h+size C.p h)))).withDensity (V0808GainSameLawFibre.mass volume (spareDensity ((Fin.last (physicalCount C.p h+size C.p h))) f₁)) →
    let ζθ := scaledReduction ζ θ
    let m := ∑ i,(physicalCoeffs ζθ s i)^2
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ
    let ζ₀ : Reduction C.p C.H := H.symm ▸ ζθ
    let b := column ζθ s v
    let f := obs E (raw (k v) b)
    let Γ := observed Λ ζ₀ s v H E
    let μ := Γ.map (side ∘ split ((Fin.last (physicalCount C.p h+size C.p h))))
    let rows := rowPair C E c ζ θ s a v k f₁ ν
    let Q₁ := fun w : (ArraySpace (M C.p h) d)×(Space d×Space d)=>‖(rows w.1).1.pos v w.2-gradient (rows w.1).1.J w.2.1‖^4
    let Q₂ := fun w : (ArraySpace (M C.p h) d)×(Space d×Space d)=>‖(rows w.1).2.pos v w.2-gradient (rows w.1).2.J w.2.1‖^4
    TameRatio f 1 →
    (densityLaw (vol d (M C.p h)) f).map (split ((Fin.last (physicalCount C.p h+size C.p h))))=
       ν ⊗ₘ observeKernel (canonicalSpare ((Fin.last (physicalCount C.p h+size C.p h))) f₁) (absoluteGain m v) →
    Integrable Q₁ μ ∧ Integrable Q₂ μ ∧
      (∫w,Q₁ w ∂μ)≤(2:ℝ)^(C.L*K) ∧ (∫w,Q₂ w ∂μ)≤(2:ℝ)^(C.L*K) := by
  obtain ⟨K,hFourth⟩ := V0806FixedFourth.of_price
  refine ⟨K,?_⟩
  intro h d C H E c hStar hist step ζ θ s a v hs hv f₁ hf₁ hM ν hνP hν
    ζθ m ξ Λ ℓ P k ζ₀ b f Γ μ rows Q₁ Q₂ hTf hNative
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  obtain ⟨hk,hk₀,hLaw⟩ := (V0808CanonicalOldLikelihood.actual C.frame h hξ hist step).2 v hv
  obtain ⟨hPrice,_,hI,_,hRead,hShift⟩ := geom C H E c hStar
  have hE := hPrice.smooth
  obtain ⟨E₀,hE₀,_⟩ := V0808GainStarChartBinding.post_rows C H E c hStar 0 0
  let E₁ := native (E₀.trans (shearPack (1/2)))
  have hRows (g₁ g₂ : ℝ) : V0808GainStarChartBinding.PostRows C g₁ g₂ E₁ := by
    obtain ⟨F₀,hF₀,hF⟩ := V0808GainStarChartBinding.post_rows C H E c hStar g₁ g₂
    have hEq : native (F₀.trans (shearPack (1/2)))=E₁ := by
      apply Equiv.ext
      intro x
      exact (congrFun (factor F₀ (1/2)) x).trans
        ((congrArg (fun F : (State d (M C.p h))≃(State d (M C.p h))=>shearAmbient (p:=C.p) (h:=h) (1/2) (F x))
          (hF₀.symm.trans hE₀)).trans ((congrFun (factor E₀ (1/2)) x).symm))
    exact hEq ▸ hF
  have hChart := V0806FixedFourthRoutes.fullTree C H E₁ ⟨_,rfl⟩ hRows
  have hE₁ := hChart.1
  have hI₁ := hChart.2.1
  let Γ₁ := observed Λ ζ₀ s v H E₁
  let g := obs E₁ (raw (k v) b)
  have hCast : (H ▸ ζ₀ : Reduction C.p (h+1))=ζθ := V0808GainStarHeightCast.round H ζθ
  have hFourth₁ : fourth Γ₁ g≤ENNReal.ofReal ((2:ℝ)^(C.L*K)) := by
    simpa only [hCast] using ((hFourth C H E₁ hChart) hist (step+1) ζ₀ hs hv (k v) hk hk₀ hLaw).2
  have hfData : Γ=densityLaw (vol d (M C.p h)) f ∧ ContDiff ℝ 2 f ∧ ∀x,0<f x := by
    simpa only [hCast] using V0806NativeFixedLengthDensity.actual Λ C.p1 ζ₀ H hs hv (k v) hk hk₀ hLaw E hE hI
  have hgData : Γ₁=densityLaw (vol d (M C.p h)) g ∧ ContDiff ℝ 2 g ∧ ∀x,0<g x := by
    simpa only [hCast] using V0806NativeFixedLengthDensity.actual Λ C.p1 ζ₀ H hs hv (k v) hk hk₀ hLaw E₁ hE₁ hI₁
  let U := shearAmbient (p:=C.p) (h:=h) (d:=d) (1/2)
  have mU : Measurable U :=
    ((continuous_fst.add ((peek (slot (p:=C.p) (h:=h) none)).continuous.const_smul (1/2:ℝ))).prodMk
      continuous_snd).measurable
  have he : (⇑E₁ : (State d (M C.p h))→(State d (M C.p h)))=U ∘ ⇑E := by
    rw [hE₀]
    exact factor E₀ (1/2)
  have hΓ₁ : Γ.map U=Γ₁ := by
    change ((wide Λ ζ₀ s v).map (⇑E ∘ take H)).map U=
      (wide Λ ζ₀ s v).map (⇑E₁ ∘ take H)
    rw [Measure.map_map mU (hE.continuous.measurable.comp (measurable_take H)),he]
    rfl
  obtain ⟨hRaw,hRaw₀⟩ := raw_jets (k v) hk hk₀ b
  have hgEq : ∀y : (State d (M C.p h)),g (U y)=f y := by
    intro y
    have hE₀' : ContDiff ℝ 3 (native E₀) := hE₀ ▸ hE
    have hI₀' : ContDiff ℝ 3 (native E₀).symm := hE₀ ▸ hI
    change obs E₁ (raw (k v) b) (U y)=obs E (raw (k v) b) y
    rw [hE₀]
    exact VisitStackAuxiliaryBPShearDensity.actual E₀ (1/2) (raw (k v) b) hRaw hRaw₀
      hE₀' hI₀' hE₁ hI₁ y
  have hsPos (y : (State d (M C.p h))) : absPosition f y=absPosition g (U y) :=
    position_translation f g (hfData.2.1.differentiable (by norm_num))
      (hgData.2.1.differentiable (by norm_num)) hfData.2.2 hgData.2.2
      (fun a=>(1/2:ℝ) • peek (slot (p:=C.p) (h:=h) none) ((0:(Space d)),a)) hgEq y
  let T := U ∘ rejoin ((Fin.last (physicalCount C.p h+size C.p h)))
  have mR : Measurable (rejoin (d:=d) ((Fin.last (physicalCount C.p h+size C.p h)))) := rejoin_measurable _
  have mT : Measurable T := mU.comp mR
  have hRe : μ.map (rejoin ((Fin.last (physicalCount C.p h+size C.p h))))=Γ := by
    unfold μ
    rw [Measure.map_map mR (side_measurable.comp (split_cont ((Fin.last (physicalCount C.p h+size C.p h)))).measurable),
      show rejoin ((Fin.last (physicalCount C.p h+size C.p h))) ∘ (side ∘ split ((Fin.last (physicalCount C.p h+size C.p h))))=id from funext (rejoin_side_split ((Fin.last (physicalCount C.p h+size C.p h)))),Measure.map_id]
  have hT : μ.map T=Γ₁ := by
    unfold T
    rw [←Measure.map_map mU mR,hRe,hΓ₁]
  let D := (lift (d:=d) c).adjoint
  let J := sidePotential (prior C) (r^2) D
  let L := fun w=>conditionalLog (prior C) (r^2) D ((Fin.last (physicalCount C.p h+size C.p h))) w f (sideTotal ((Fin.last (physicalCount C.p h+size C.p h))) w f)
  have hr : 0<r := Real.sqrt_pos.mpr (by norm_num)
  have hD : ∀u,D (atom ((Fin.last (physicalCount C.p h+size C.p h))) u).2=0 := by
    intro u
    change (lift c).adjoint (atom ((Fin.last (physicalCount C.p h+size C.p h))) u).2=0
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
  have hβ : precisionGain v≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<v) (by linarith : 0<1+v))).ne'
  have hJ (w : (ArraySpace (M C.p h) d)) : ContDiff ℝ 2 (J w) := sidePotential_C2 (prior C) (sq_pos_of_pos hr) D w
  have hTame := hTf
  obtain ⟨hfC,F₀,_,b₀,_,_,hF₀,_,hb₀,_,_,hu,_,_⟩ := hTame
  have hTot (w : (ArraySpace (M C.p h) d)) : 0<sideTotal ((Fin.last (physicalCount C.p h+size C.p h))) w f :=
    sideTotal_pos ((Fin.last (physicalCount C.p h+size C.p h))) w f hfC.continuous hfData.2.2 hF₀ hb₀ hu
  have cL (w : (ArraySpace (M C.p h) d)) : ContDiff ℝ 2 (L w) := by
    have hR : ContDiff ℝ 2 (fibreMap ((Fin.last (physicalCount C.p h+size C.p h))) w : (Space d×Space d)→(State d (M C.p h))) := by
      unfold fibreMap
      exact (contDiff_fst.prodMk contDiff_const).add ((atom ((Fin.last (physicalCount C.p h+size C.p h)))).contDiff.comp contDiff_snd)
    have hG : ContDiff ℝ 2 (fun y : (Space d×Space d)=>Real.exp (-J w y.1)*stdDensity y.2) :=
      ((Real.contDiff_exp.comp ((hJ w).comp contDiff_fst).neg).mul (stdDensity_contDiff.comp contDiff_snd))
    exact (((hfData.2.1.comp hR).div_const _).div hG
      (fun y=>(mul_pos (Real.exp_pos _) (stdDensity_pos _)).ne')).log
      (fun y=>(div_pos (div_pos (hfData.2.2 _) (hTot _)) (mul_pos (Real.exp_pos _) (stdDensity_pos _))).ne')
  have hErased : ∀ᵐ w ∂μ,readBlock ((Fin.last (physicalCount C.p h+size C.p h))) w.1=0 := by
    unfold μ
    have hm₀ : MeasurableSet {w : (ArraySpace (M C.p h) d)×(Space d×Space d) | readBlock ((Fin.last (physicalCount C.p h+size C.p h))) w.1=0} :=
      measurableSet_eq_fun ((readBlock ((Fin.last (physicalCount C.p h+size C.p h)))).continuous.measurable.comp measurable_fst) measurable_const
    apply (ae_map_iff (side_measurable.comp (split_cont ((Fin.last (physicalCount C.p h+size C.p h)))).measurable).aemeasurable hm₀).2
    apply ae_of_all
    intro y
    change peek ((Fin.last (physicalCount C.p h+size C.p h))) (V0808GainPhysicalSplitMap.erase ((Fin.last (physicalCount C.p h+size C.p h))) y)=0
    rw [V0808GainPhysicalSplitMap.erase,map_sub,peek_atom,ite_eq_left rfl,sub_self]
  have hp : ∀ᵐ w ∂μ,Q₁ w=‖absPosition g (T w)‖^4 ∧ Q₂ w=‖absPosition g (T w)‖^4 := by
    filter_upwards [hErased] with w hw
    obtain ⟨hU,_⟩ := V0808GainExactUpperSide.actual ν ((Fin.last (physicalCount C.p h+size C.p h))) f₁ hf₁ hν E hE hI hRead hShift
      (k v) hk hk₀ b hTf hGain hβ hNative (prior C) (sq_pos_of_pos hr) D hD w.1 hw
    have e₁ : Function.uncurry ((rows w.1).1.upper v)=L w.1 := by
      let κ := (canonicalSpare ((Fin.last (physicalCount C.p h+size C.p h))) f₁).comap (fun x : (Space d)=>(x,w.1)) (measurable_id.prodMk measurable_const)
      change Function.uncurry (relativeJointLog κ
        (positionOffset ((Fin.last (physicalCount C.p h+size C.p h))) w.1 f₁ (sideTotal ((Fin.last (physicalCount C.p h+size C.p h))) w.1 f₁) (J w.1)) (gain m v))=_
      rw [gain,max_eq_right hv]
      exact hU
    have e₂ : Function.uncurry ((rows w.1).2.upper v)=L w.1 := e₁
    have hD₁ : DifferentiableAt ℝ (Function.uncurry ((rows w.1).1.upper v)) w.2 :=
      e₁.symm ▸ (cL w.1).differentiable (by norm_num) w.2
    have hD₂ : DifferentiableAt ℝ (Function.uncurry ((rows w.1).2.upper v)) w.2 :=
      e₂.symm ▸ (cL w.1).differentiable (by norm_num) w.2
    have ePos₁ : (rows w.1).1.pos v w.2=posScore (L w.1) w.2 :=
      (posScore_eq_gradient _ _ hD₁).symm.trans (congrArg (fun L₀=>posScore L₀ w.2) e₁)
    have ePos₂ : (rows w.1).2.pos v w.2=posScore (L w.1) w.2 :=
      (posScore_eq_gradient _ _ hD₂).symm.trans (congrArg (fun L₀=>posScore L₀ w.2) e₂)
    have hGap : posScore (L w.1) w.2-gradient (J w.1) w.2.1=absPosition g (T w) :=
      (atSide f (hfData.2.1.differentiable (by norm_num)) hfData.2.2
        ((Fin.last (physicalCount C.p h+size C.p h))) w.1 (J w.1) ((hJ w.1).differentiable (by norm_num)) (L w.1)
        ((cL w.1).differentiable (by norm_num)) (hTot w.1) (fun _=>rfl) w.2).trans
        (hsPos (fibreMap ((Fin.last (physicalCount C.p h+size C.p h))) w.1 w.2))
    constructor
    · change ‖(rows w.1).1.pos v w.2-gradient (J w.1) w.2.1‖^4=_
      rw [ePos₁,hGap]
    · change ‖(rows w.1).2.pos v w.2-gradient (J w.1) w.2.1‖^4=_
      rw [ePos₂,hGap]
  obtain ⟨hI₁,hB₁⟩ := projection_bill μ Γ₁ T mT hT g hgData.2.1 hgData.2.2 Q₁
    (hp.mono (fun _ h=>h.1)) (by positivity) hFourth₁
  obtain ⟨hI₂,hB₂⟩ := projection_bill μ Γ₁ T mT hT g hgData.2.1 hgData.2.2 Q₂
    (hp.mono (fun _ h=>h.2)) (by positivity) hFourth₁
  exact ⟨hI₁,hI₂,hB₁,hB₂⟩

end
end ColdStartV13.V0808GainStarPairedFourth
#assert_standard_axioms ColdStartV13.V0808GainStarPairedFourth.universal
#print axioms ColdStartV13.V0808GainStarPairedFourth.universal
