import ColdStartV13.V0903TimeDataBudget
import ColdStartV13.V0903TimeCanonicalCompact
import ColdStartV13.V0903TimeWindowObservables
import ColdStartV13.V0903TimeSurvivalReceiver
namespace ColdStartV13.V0903TimeDataTerminal
open Real Filter Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning (Space ArraySpace)
open VisitNativeAncestralDensity (State vol)
open VisitStackAuxiliaryFullLabels (M)
open VisitActualTraceSlots (physicalCount)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitNativeTraceRead (peek)
open VisitTerminalFullArrayPack (native)
open VisitEdropNativeImpulseMap (chartMap)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitSubarrayCoordinates (spareCompletion)
open VisitLengthDensity (lo hi law)
open VisitLengthEnds (cutoffConstant tailConstant)
open ClockSurvivalTablePrice (survivalMeasure)
open V0903TimeSurvivalReceiver (factor)
open VisitTerminalRankLift (gain)
open VisitPrecisionAverage (endPoint)
open OuterTableColumns (bracketMeasure)
open VisitStackAuxiliaryBPNativeShear (shearAmbient unshearAmbient)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open GibbsCurvature (gibbs scaledPotential)
open HeatTail (heatLaw)
open HeatEquation (density)
open GaussianConvolution (smoothedPotential)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open VisitObservedPhaseWhite (momentumObservedLaw)
open V0903TimePhysicalKL (fullRead normalized integrand kept moved)
open V0903TimeOriginalFamily (fill)
open V0903TimeTwoNoise (shear)
open V0903TimeProjectedSign (yinj ninj oinj)
open V0903TimeScoreCoordinates (mark)
open VisitComplementDensity (pairDensity)
open VisitAmbientGainPDE (raw full)
open VisitChartContinuity (obs)
open RelativeDeBruijn (densityLaw logRatio)
open scoped MeasureTheory ENNReal Topology
noncomputable section
variable {d:ℕ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size
local notation "A₀" => (X×X)×X
local notation "A₁" => X×X

/-- The absolute terminal bracket price gives each signed fibre as well as
the true product-domain integral. The fixed-s conclusion does not silently
replace every interior point by an almost-everywhere statement. -/
theorem domain (d j:ℕ){L R:ℝ}(hL:1≤L)(f:ℝ→ℝ→ℝ)
    (mf:Measurable (fun z:Ioo lo hi×Ici (10:ℝ)=>f z.1.val z.2.val))
    (cap:∀s∈Ioo lo hi,(∫⁻p,ENNReal.ofReal |f s p| ∂bracketMeasure L)≤ENNReal.ofReal R):
    (∀s∈Ioo lo hi,Integrable (f s) (bracketMeasure L)) ∧
    Integrable (fun z:ℝ×ℝ=>f z.1 z.2) ((law d j).prod (bracketMeasure L)):=by
  let :IsProbabilityMeasure (bracketMeasure L):=VisitBracketProbability.bracket_probability hL
  refine ⟨?_,V0903TimeJointDomain.native d j hL f mf cap⟩
  intro s hs
  have hh:∀ᵐt ∂Measure.dirac s,t∈Ioo lo hi:=by
    rw [ae_dirac_eq]
    exact hs
  have ii:=(V0903TimeJointDomain.finite (Measure.dirac s) hh hL f mf cap).prod_right_ae
  rw [ae_dirac_eq] at ii
  exact ii

/-- Pull back the two true jointly Borel normalized densities along the
explicit time/precision window, before specializing the finite bank. -/
private theorem normalized_on_window {m:ℕ} {B Y Z:Type*}
    [MeasurableSpace B] [MeasurableSpace Y] [MeasurableSpace Z]
    (I:Set ℝ) (f:ℝ→State d (m+1)→ℝ) (hf:∀t∈I,Measurable (f t))
    (jf:∀t∈I,∀z,DifferentiableAt ℝ (fun u=>f u z) t)
    (η:ℝ→Fin m→ℝ) (cη:Continuous η) (i:Fin m) (c:ℝ) (base:State d (m+1)→L[ℝ]X)
    (q:Measure Z) [SFinite q] (dropMap:Y×Z→((State d (m+1)×X)×X))
    (hd:Measurable dropMap) (e:B→I×ℝ) (he:Measurable e) :
    Measurable (fun w:B×Y=>
      normalized q dropMap (integrand f η i (gain (e w.1).2) c base) (e w.1).1.val w.2) := by
  let r : B×Y→(I×ℝ)×Y := fun w=>(e w.1,w.2)
  have mr : Measurable r := (he.comp measurable_fst).prodMk measurable_snd
  exact (V0903TimeBorelPhysical.normalized_borel (m:=m) (d:=d) (Y:=Y) (Z:=Z) I f hf jf η cη i c base q dropMap hd).comp mr

set_option maxHeartbeats 900000 in
/-- The signed terminal pairing paid on the original native closed time
family. The same terminal chart, old unit likelihood, and both measured
Haar scores are available in the conclusion for endpoint identification.
The only quantitative inputs are those of the selected finite-precision
upper array, on its actual survival and bounded extended windows. -/
theorem actual (D:Data d)(hd:0<d)(H:D.H=(D.H-1)+1)
    (C₀ C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (ec:⇑C=chartMap D.frame 0 0)(es:⇑C=shearAmbient (p:=D.p) (h:=D.H-1) (1/2) ∘ ⇑C₀)
    (hist:ℕ→ℝ×ℝ)(step:ℕ)(ζ:Reduction D.p D.H)(k:ℝ→Joint X→ℝ)(I K:ℝ)(hI:0≤I)(hK:0≤K)(j:ℕ)(Jmax:ℝ≥0∞):
    let h:=D.H-1
    let m:=physicalCount D.p h+Wn D.p h
    let i:Fin m:=⟨0,by change 0<physicalCount D.p h+Wn D.p h;have:0<physicalCount D.p h:=Nat.zero_lt_succ _;omega⟩
    let ξ:=Precision.ξ D.A D.k D.κ
    let Λ:=phaseLaw D.frame h ξ hist (step+1)
    let _ :IsProbabilityMeasure Λ:=(phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
    let ζ':Reduction D.p (h+1):=H ▸ ζ
    let η:=physicalCoeffs ζ'
    let c:=fun t=>spareCompletion (η t)
    let μ:=fun s=>(fill Λ (c s)).map C
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let J:=smoothedPotential prior r
    let γ:=stdGaussian X
    let Z:=fun s=>((μ s).prod γ).prod γ
    let g:=pairDensity (E:=X) (pairDensity (E:=X) (density prior (r^2)))
    let q:=pairDensity (E:=X) (density prior 1)
    let v:=V0903ClockPhysicalAxes.billVector ζ'
    let Ω:=fun s p=>V0903QuantitativeOmega.native D H Λ ζ C₀ C J (k p) s p v
    let e:=ENNReal.ofReal ((2:ℝ)^(-4*(D.L:ℝ))*(1+I+K))
    let t:=4*(D.a*(1/2:ℝ))^2
    let A:A₀→L[ℝ]A₁:=(shear (1/2)).prodMap (ContinuousLinearMap.id ℝ X)
    let T:=fun s p=>fullRead (d:=d) (η s) i (gain p)
    (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) (k p)) →
    (∀s∈Ioo lo hi,∀p∈Icc 10 (endPoint D.L+6),Ω s p≤ENNReal.ofReal (4*(D.q⁻¹^577*(1+K)+I))) →
    (∫⁻s,∫⁻p,Ω s (max 10 p) ∂bracketMeasure D.L ∂survivalMeasure d j)≤Jmax →
    ∃k₁:Joint X→ℝ, ContDiff ℝ 2 k₁ ∧ (∀z,0<k₁ z) ∧
    let f:=fun s=>obs C (raw k₁ (c s))
    let F:=fun s p=>normalized volume V0903TimePhysicalDrop.keep.symm (integrand f η i (gain p) 1 0) s
    let F':=fun s p=>normalized (vol d (m+1)) V0903TimePhysicalDrop.projected.symm
      (integrand f η i (gain p) (1/2) (fst ℝ X (ArraySpace (m+1) d))) s
    let pre:=fun s p=>(∫z,inner ℝ (mark (logRatio (F s p) g) yinj (T s p z))
      (mark (logRatio (F s p) g) oinj (T s p z)) ∂Z s)/gain p
    let post:=fun s p=>(∫z,inner ℝ (mark (logRatio (F' s p) q) (inl ℝ X X) (A (T s p z)))
      (mark (logRatio (F' s p) q) (inr ℝ X X) (A (T s p z))) ∂Z s)/gain p
    (∀s∈Icc lo hi,μ s=densityLaw (vol d (m+1)) (f s) ∧
      VisitFiniteGaussianProjection.TameRatio (f s) 1 ∧ ContDiff ℝ 2 (f s) ∧ IsProbabilityMeasure (μ s) ∧
      (∀x,DifferentiableAt ℝ (fun t=>f t x) s) ∧
      ∃U>0,∃a>0,∀ᶠt in 𝓝 s,μ t=densityLaw (vol d (m+1)) (f t) ∧ Measurable (f t) ∧
        ∀x,0≤f t x ∧ f t x≤U*exp (-a*‖x‖^2)) ∧
    (∀s∈Ico lo hi,∀p,10≤p →
      let ν:=(volume:Measure X).prod (volume:Measure X)
      let τ:=ν.prod (volume:Measure X)
      ((Z s).map (T s p)=densityLaw τ (F s p) ∧ V0903TimeScoreCoordinates.Domain («X»:=X) τ (F s p) g) ∧
      ((Z s).map (A.comp (T s p))=densityLaw ν (F' s p) ∧ V0903TimeScoreCoordinates.Domain («X»:=X) ν (F' s p) q)) ∧
    Measurable (fun w : Ioo lo hi × Ici (10:ℝ) => pre w.1.val w.2.val) ∧
    Measurable (fun w : Ioo lo hi × Ici (10:ℝ) => post w.1.val w.2.val) ∧
    (∀s∈Ioo lo hi,Integrable (fun p=>pre s p-post s p) (bracketMeasure D.L)) ∧
    Integrable (fun z:ℝ×ℝ=>pre z.1 z.2-post z.1 z.2) ((law d j).prod (bracketMeasure D.L)) ∧
    ENNReal.ofReal (∫s,∫p,pre s p-post s p ∂bracketMeasure D.L ∂law d j)≤
      2*(ENNReal.ofReal (cutoffConstant D.L)*(factor D.L t*(Jmax+e))+
        ENNReal.ofReal (tailConstant D.L)*((factor D.L t*(ENNReal.ofReal (4*(D.q⁻¹^577*(1+K)+I))+e))*ENNReal.ofReal hi)):=by
  intro h m i ξ Λ _ ζ' η c μ prior r J γ Z g q v Ω e t A T hk cap surv
  let R₀:=((heatLaw prior (r^2)).prod γ).prod γ
  let R₁:=(heatLaw prior 1).prod γ
  let loss:=fun p s=>(klDiv (moved μ η i (gain p) s) R₀).toReal-(klDiv (kept μ η i (gain p) s) R₁).toReal
  obtain ⟨k₁,ck₁,pk₁,source,reads,diff,R,paid⟩:=
    V0903TimeDataBudget.actual D hd H C₀ C ec es hist step ζ k I K hI hK hk cap
  refine ⟨k₁,ck₁,pk₁,?_⟩
  intro f F F' pre post
  refine ⟨source,reads,?_⟩
  have hL:(1:ℝ)≤D.L:=by exact_mod_cast D.pars.2.2
  have hr:0<r:=by dsimp [r];norm_num
  have hr':r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
  let :IsProbabilityMeasure prior:=(SmoothGibbsCurvature.v13_normalized_posterior_curvature
    D.hk D.pars.1 hr hr' D.hsc D.hU.differentiable_one D.hlip D.x₀ D.hmode).1
  let :IsProbabilityMeasure (heatLaw prior 1):=HeatEndpoint.isProbabilityMeasure_heatLaw prior 1
  let :IsProbabilityMeasure (heatLaw prior (r^2)):=HeatEndpoint.isProbabilityMeasure_heatLaw prior (r^2)
  let B:Type:=Ioo lo hi×Ici (10:ℝ)
  let I₀:=Icc lo hi
  let ℓ:=fun w:B=>w.1.val
  let b:=fun w:B=>w.2.val
  let width:=fun w:B=>(⟨ℓ w,⟨w.1.property.1.le,w.1.property.2.le⟩⟩:I₀)
  let idx:B→I₀×ℝ:=fun w=>(width w,b w)
  have mb:Measurable b:=measurable_subtype_coe.comp measurable_snd
  have mℓ : Measurable ℓ := measurable_subtype_coe.comp measurable_fst
  have mw : Measurable width := mℓ.subtype_mk (h:=fun w=>⟨w.1.property.1.le,w.1.property.2.le⟩)
  have mi:Measurable idx:=mw.prodMk mb
  let α:Continuous η:=(contDiff_pi.2 (fun j=>contDiff_id.mul contDiff_const):ContDiff ℝ 1 η).continuous
  have mf:∀s∈I₀,Measurable (f s):=fun s hs=>(source s hs).2.2.1.continuous.measurable
  have df:∀s∈I₀,∀z,DifferentiableAt ℝ (fun u=>f u z) s:=fun s hs=>(source s hs).2.2.2.2.1
  let ν:=(volume:Measure X).prod (volume:Measure X)
  let τ:=ν.prod (volume:Measure X)
  let drop₀ := (V0903TimePhysicalDrop.keep (d:=d) (m:=m+1)).symm
  let drop₁ := (V0903TimePhysicalDrop.projected (d:=d) (m:=m+1)).symm
  let : SFinite (vol d (m+1)) :=
    inferInstanceAs (SFinite ((volume : Measure X).prod (volume : Measure (ArraySpace (m+1) d))))
  have fullB:Measurable (fun w:B×A₀=>F (ℓ w.1) (b w.1) w.2) := by
    dsimp only [F]
    exact normalized_on_window (d:=d) (m:=m) (B:=B) (Y:=A₀) (Z:=ArraySpace (m+1) d)
      I₀ f mf df η α i 1 0 volume drop₀ drop₀.continuous.measurable idx mi
  have keptB:Measurable (fun w:B×A₁=>F' (ℓ w.1) (b w.1) w.2) := by
    dsimp only [F']
    exact normalized_on_window (d:=d) (m:=m) (B:=B) (Y:=A₁) (Z:=State d (m+1))
      I₀ f mf df η α i (1/2) (fst ℝ X (ArraySpace (m+1) d))
      (vol d (m+1)) drop₁ drop₁.continuous.measurable idx mi
  have mβ:Measurable (fun w:B=>gain (b w)):=Real.continuous_sqrt.measurable.comp (mb.div (measurable_const.add mb))
  have pZ(w:B):IsProbabilityMeasure (Z (ℓ w)):=by
    let :IsProbabilityMeasure (μ (ℓ w)):=(source _ (width w).property).2.2.2.1
    dsimp only [Z,γ];infer_instance
  have dB(w:B):=reads (ℓ w) ⟨w.1.property.1.le,w.1.property.2⟩ (b w) w.2.property
  have hr₀:=V0903OriginalReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  have mg:Measurable g:=(hr₀.2.1.continuous.measurable.comp measurable_fst).mul
    (VisitComplementDensity.stdDensity_contDiff.continuous.measurable.comp measurable_snd)
  have hr₁:=V0903OriginalReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode (r:=1) zero_lt_one le_rfl
  have mq:Measurable q:=by simpa only [one_pow] using hr₁.2.1.continuous.measurable
  have h₀:=V0903TimeWindowObservables.actual (fun w:B=>Z (ℓ w)) pZ (fun w=>T (ℓ w) (b w)) (fun w=>(T _ _).continuous.measurable)
    τ R₀ (fun w=>F (ℓ w) (b w)) fullB g mg yinj oinj _ mβ (fun w=>(dB w).1)
  have h₁:=V0903TimeWindowObservables.actual (fun w:B=>Z (ℓ w)) pZ (fun w=>A.comp (T (ℓ w) (b w)))
    (fun w=>(A.comp (T _ _)).continuous.measurable) ν R₁ (fun w=>F' (ℓ w) (b w)) keptB q mq (inl ℝ X X) (inr ℝ X X) _ mβ (fun w=>(dB w).2)
  have moved_eq (w:B): moved μ η i (gain (b w)) (ℓ w)=(Z (ℓ w)).map (T (ℓ w) (b w)) :=
    V0903ClockPhysicalReadSame.moved μ η i (gain (b w)) (ℓ w)
  have kept_eq (w:B): kept μ η i (gain (b w)) (ℓ w)=(Z (ℓ w)).map (A.comp (T (ℓ w) (b w))) := by
    calc
      _ = (moved μ η i (gain (b w)) (ℓ w)).map A :=
        V0903ClockPhysicalReadSame.kept μ η i (gain (b w)) (ℓ w)
      _ = ((Z (ℓ w)).map (T (ℓ w) (b w))).map A := congrArg (fun P=>P.map A) (moved_eq w)
      _ = _ := Measure.map_map A.continuous.measurable (T (ℓ w) (b w)).continuous.measurable
  have mD:Measurable (fun w:B=>loss (b w) (ℓ w)):=by
    simpa only [loss,moved_eq,kept_eq,Pi.sub_def] using h₀.1.sub h₁.1
  have mT:Measurable (fun w:B=>pre (ℓ w) (b w)-post (ℓ w) (b w)):=h₀.2.sub h₁.2
  have db:=domain d j hL (fun s p=>pre s p-post s p) mT (fun s hs=>(paid s hs).2.2)
  refine ⟨h₀.2,h₁.2,db.1,db.2,?_⟩
  apply V0903TimeSurvivalReceiver.actual d j hL (fun s p=>loss p s) (fun s p=>pre s p-post s p) Ω (C:=factor D.L t)
    (R:=e) (B:=ENNReal.ofReal (4*(D.q⁻¹^577*(1+K)+I))) (J:=Jmax)
    (by unfold factor; finiteness) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top mD mT ?closed
    ⟨R,fun s hs=>(paid s hs).2.2⟩ (fun s hs p hp=>cap s hs p ⟨hp.1.le,by linarith only [hp.2]⟩) surv ?cost
  case closed =>
    intro p hp
    have hc:=V0903TimeCanonicalCompact.actual D hist step ζ' (V0903TimeUniformNormal.scalar hp).2.2.1
    have eg:μ=fun s=>(fill Λ (c s)).map (chartMap D.frame 0 0):=funext fun s=>congrArg (fill Λ (c s)).map ec
    have ch:ContinuousOn (loss p) (Icc lo hi) ∧ IntervalIntegrable (deriv (loss p)) volume lo hi:=by
      simpa only [loss,eg,η,i,m,h,c,Λ,ξ,R₀,R₁,γ,r,prior,lo,hi] using hc
    exact ⟨ch.1,fun s hs=>diff s hs p hp,ch.2⟩
  case cost =>
    intro s hs
    have h:=paid s hs
    have U:=V0903TimeSurvivalReceiver.collect D.L t (∫⁻p,Ω s p ∂bracketMeasure D.L) e
    exact ⟨h.2.1.trans U.2,h.1.trans U.1⟩
end
end ColdStartV13.V0903TimeDataTerminal
#assert_standard_axioms ColdStartV13.V0903TimeDataTerminal.actual
