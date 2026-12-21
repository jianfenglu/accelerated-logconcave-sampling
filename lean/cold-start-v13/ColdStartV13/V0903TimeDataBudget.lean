import ColdStartV13.VisitTerminalScheduledSourceEntropy
import ColdStartV13.V0903TimeDataSign
import ColdStartV13.V0903TimeDataNormal
import ColdStartV13.V0903TimeUniformPair
import ColdStartV13.V0903TimeUniformNormal
import ColdStartV13.V0903TimeSignedReceiver
import ColdStartV13.V0903TimeBorelPhysical
import ColdStartV13.V0903QuantitativeUpperTame
import ColdStartV13.V0903ClockPhysicalReadSame
import ColdStartV13.V0903ClockShearNativeBracket
import ColdStartV13.V0903ClockRemainderPaid

namespace ColdStartV13.V0903TimeDataBudget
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
open VisitLengthDensity (lo hi)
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

/-- Restrict the true jointly Borel physical density to a deterministic
length, before specializing its abstract coordinate bank to the scheduled tree. -/
private theorem fixed_normalized_borel {m:ℕ} {Y Z:Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (I:Set ℝ) (f:ℝ→State d (m+1)→ℝ) (hf:∀t∈I,Measurable (f t))
    (jf:∀t∈I,∀z,DifferentiableAt ℝ (fun u=>f u z) t)
    (η:ℝ→Fin m→ℝ) (cη:Continuous η) (i:Fin m) (c:ℝ) (base:State d (m+1)→L[ℝ]X)
    (q:Measure Z) [SFinite q] (dropMap:Y×Z→((State d (m+1)×X)×X))
    (hd:Measurable dropMap) (s:ℝ) (hs:s∈I) :
    Measurable (fun w:Ici (10:ℝ)×Y=>normalized q dropMap (integrand f η i (gain w.1.val) c base) s w.2) := by
  let b : Ici (10:ℝ)→I×ℝ := fun p=>(⟨s,hs⟩,p.val)
  have mb : Measurable b := measurable_const.prodMk measurable_subtype_coe
  let e : Ici (10:ℝ)×Y→(I×ℝ)×Y := fun w=>(b w.1,w.2)
  have me : Measurable e := (mb.comp measurable_fst).prodMk measurable_snd
  exact (V0903TimeBorelPhysical.normalized_borel (m:=m) (d:=d) (Y:=Y) (Z:=Z) I f hf jf η cη i c base q dropMap hd).comp me

set_option maxHeartbeats 900000 in
/-- Fixed-s projection bill on the exact whole-tree source. The same
old unit likelihood is used on all times and precisions. The right
side includes the correct finite-precision derivative cost and the
actual three-row old-mark price, rather than a rough Fisher term. -/
theorem actual (D:Data d)(hd:0<d)(H:D.H=(D.H-1)+1)
    (C₀ C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (ec:⇑C=chartMap D.frame 0 0)(es:⇑C=shearAmbient (p:=D.p) (h:=D.H-1) (1/2) ∘ ⇑C₀)
    (hist:ℕ→ℝ×ℝ)(step:ℕ)(ζ:Reduction D.p D.H)(k:ℝ→Joint X→ℝ)(I K:ℝ)(hI:0≤I)(hK:0≤K):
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
    let R₀:=((heatLaw prior (r^2)).prod γ).prod γ
    let R₁:=(heatLaw prior 1).prod γ
    let g:=pairDensity (E:=X) (pairDensity (E:=X) (density prior (r^2)))
    let q:=pairDensity (E:=X) (density prior 1)
    let v:=V0903ClockPhysicalAxes.billVector ζ'
    let Ω:=fun s p=>V0903QuantitativeOmega.native D H Λ ζ C₀ C J (k p) s p v
    let Mₛ:=fun s=>∫⁻p,Ω s p ∂bracketMeasure D.L
    let e:=ENNReal.ofReal ((2:ℝ)^(-4*(D.L:ℝ))*(1+I+K))
    let Jₛ:=fun s=>Mₛ s+e
    let t:=4*(D.a*(1/2:ℝ))^2
    let A:A₀→L[ℝ]A₁:=(shear (1/2)).prodMap (ContinuousLinearMap.id ℝ X)
    let T:=fun s p=>fullRead (d:=d) (η s) i (gain p)
    let loss:=fun p s=>(klDiv (moved μ η i (gain p) s) R₀).toReal-(klDiv (kept μ η i (gain p) s) R₁).toReal
    (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) (k p)) →
    (∀s∈Ioo lo hi,∀p∈Icc 10 (endPoint D.L+6),Ω s p≤ENNReal.ofReal (4*(D.q⁻¹^577*(1+K)+I))) →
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
    (∀s∈Ioo lo hi,∀p,10≤p→DifferentiableAt ℝ (loss p) s) ∧
    ∃roughCap:ℝ,∀s∈Ioo lo hi,
      (∫⁻p,ENNReal.ofReal |deriv (loss p) s-(1/2:ℝ)*(pre s p-post s p)| ∂bracketMeasure D.L)≤
      ENNReal.ofReal (1/2)*(ENNReal.ofReal ((13+3*t)*exp 2)*Jₛ s+
        (ENNReal.ofReal (2*(1+endPoint D.L)^2)*(ENNReal.ofReal (1/2)*Mₛ s+ENNReal.ofReal (exp 2)*Jₛ s)+e)+
        ENNReal.ofReal (60*exp 2)*Jₛ s) ∧
      (∫⁻p,ENNReal.ofReal |loss p s| ∂bracketMeasure D.L)≤ENNReal.ofReal (exp 2)*Jₛ s ∧
      (∫⁻p,ENNReal.ofReal |pre s p-post s p| ∂bracketMeasure D.L)≤ENNReal.ofReal roughCap := by
  intro h m i ξ Λ _ ζ' η c μ prior r J γ Z R₀ R₁ g q v Ω Mₛ e Jₛ t A T loss hk cap
  obtain ⟨E₀,row,⟨cc,ci,sp,tr⟩,all⟩:=V0903TimeDataSign.actual D
  have eqC:C=native E₀:=Equiv.ext (fun x=>congrFun (ec.trans
    (V0903SelectedChart.actual D.frame D.p1 0 0 (native E₀) E₀ rfl (row 0 0)).symm) x)
  subst C
  obtain ⟨k₁,ck₁,pk₁,source,sign⟩:=all hist step ζ'
  refine ⟨k₁,ck₁,pk₁,?_⟩
  intro f F F' pre post
  refine ⟨source,fun s hs p hp=>(sign s hs p hp).1,
    fun s hs p hp=>(sign s ⟨hs.1.le,hs.2⟩ p hp).2.2.differentiableAt,?_⟩
  let α:Continuous η:=(contDiff_pi.2 (fun j=>contDiff_id.mul contDiff_const):ContDiff ℝ 1 η).continuous
  obtain ⟨Rg,pRg,rBound⟩:=V0903TimeUniformNormal.actual D.L μ f η α i (fun s hs=>(source s hs).2.2.2.2.2)
  let Bpos:=(13+3*t)*((2:ℝ)^(20*(D.L:ℝ))*(1+I+K))
  have pS:0≤1+I+K:=by linarith only [hI,hK]
  have pt:0≤t:=by dsimp only [t];positivity
  have pB:0≤Bpos:=by dsimp only [Bpos];positivity
  refine ⟨2*Bpos+5*Rg,?_⟩
  intro s hs
  let C:=native E₀
  have ps:s∈Icc (0:ℝ) (1/16):=⟨(show (0:ℝ)≤lo by norm_num [lo]).trans hs.1.le,hs.2.le⟩
  have si:s∈Ico (1/32:ℝ) (1/16):=⟨hs.1.le,hs.2⟩
  have sc:s∈Icc (1/32:ℝ) (1/16):=⟨hs.1.le,hs.2.le⟩
  obtain ⟨lf,tf,cf,pr,_,_⟩:=source s sc
  let :IsProbabilityMeasure (μ s):=pr
  have pf:= (VisitTerminalBetaTameLogGradient.actual (f s) tf).1
  obtain ⟨mom,_,analytic,jets⟩:=V0903TimeAnalyticRead.original D hist step ζ' E₀ (row 0 0) si (f s) cf.continuous pf lf
  have hL:(1:ℝ)≤D.L:=by exact_mod_cast D.pars.2.2
  let S₀:=1+I+K
  have hS:0≤S₀:=by dsimp only [S₀];linarith
  have cap':∀p∈Icc 10 (endPoint D.L+2),Ω s p≤ENNReal.ofReal ((2:ℝ)^(20*(D.L:ℝ))*S₀):=by
    intro p hp
    have a:0≤D.q⁻¹^577*(1+K)+I:=by have:=D.frame.q_pos;positivity
    exact (cap s hs p ⟨hp.1,by linarith only [hp.2]⟩).trans
      (ENNReal.ofReal_le_ofReal (V0903QuantitativeTail.cap D hI hK (by linarith only [a])))
  let ν:=(volume:Measure X).prod (volume:Measure X)
  let ν₀:=ν.prod (volume:Measure X)
  let : ν.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : ν₀.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have reads(p:ℝ)(hp:10≤p):((Z s).map (T s p)=densityLaw ν₀ (F s p) ∧
      V0903TimeScoreCoordinates.Domain («X»:=X) ν₀ (F s p) g) ∧
      ((Z s).map (A.comp (T s p))=densityLaw ν (F' s p) ∧
      V0903TimeScoreCoordinates.Domain («X»:=X) ν (F' s p) q):=(sign s si p hp).1
  have after_eq : VisitTerminalBetaPhysicalKeepRead.after (E:=X) (1/2)=A :=
    ContinuousLinearMap.ext (fun _=>rfl)
  have nestedReads (p:ℝ)(hp:10≤p):
      ((Z s).map (T s p)=densityLaw ν₀ (F s p) ∧ V0903TimeScoreCoordinates.Domain («X»:=X) ν₀ (F s p) g) ∧
      (((Z s).map (T s p)).map A=densityLaw ν (F' s p) ∧ V0903TimeScoreCoordinates.Domain («X»:=X) ν (F' s p) q) := by
    rw [Measure.map_map A.continuous.measurable (T s p).continuous.measurable]
    exact reads p hp
  have sheared:=V0903ClockShearNativeBracket.actual D hd H Λ ζ ps C₀ C cc ci sp tr es
    k (fun p hp=>(hk p hp).1) (fun p hp=>(hk p hp).2.1) (fun p hp=>(hk p hp).2.2)
    (f s) analytic pf tf jets i v (F s) (F' s) hL hS pr lf (by
      intro p hp
      simpa only [after_eq] using nestedReads p hp) cap'
  have hr:0<r:=by dsimp [r];norm_num
  have hr':r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
  let :IsProbabilityMeasure prior:=(SmoothGibbsCurvature.v13_normalized_posterior_curvature
    D.hk D.pars.1 hr hr' D.hsc D.hU.differentiable_one D.hlip D.x₀ D.hmode).1
  let :IsProbabilityMeasure (heatLaw prior 1):=HeatEndpoint.isProbabilityMeasure_heatLaw prior 1
  have hξ:0<ξ:=(VisitPostChartClockRank.parameters D.hA (zero_le_one.trans D.hk) D.hku).2.1
  have fin:klDiv Λ R₁≠⊤:=(VisitTerminalScheduledSourceEntropy.actual D.frame h hξ hist step prior).1
  have cJ:ContDiff ℝ 2 J:=GaussianConvolution.smoothedPotential_contDiff prior hr
  have c₀: Differentiable ℝ C₀:=by
    have eqF:⇑C₀=(unshearAmbient (p:=D.p) (h:=h) (1/2)) ∘ ⇑C:=by
      funext y
      simp only [Function.comp_apply]
      rw [show C y=shearAmbient (1/2) (C₀ y) from congrFun es y]
      apply Prod.ext
      · change (C₀ y).1=(C₀ y).1+(1/2:ℝ) • peek _ (C₀ y)-(1/2:ℝ) • peek _ (C₀ y)
        abel
      · rfl
    rw [eqF]
    exact (unshearAmbient (p:=D.p) (h:=h) (1/2)).differentiable.comp (cc.differentiable (by norm_num))
  obtain ⟨Lip,_,_,lip,_⟩:=(V0903QuantitativeUpperTame.canonical D C ec).1
  have rows:=V0903ClockRemainderPaid.integrated D H Λ (heatLaw prior 1) fin ζ ps i k₁ ck₁ pk₁ J cJ C₀ C c₀ cc ci lip es sp tr
    D.L S₀ hL hS k pr lf tf (fun p hp=>hk p hp.1) cap'
  have norms:=V0903TimeDataNormal.actual D hd H C₀ C ec es hist step 0 ζ hs i k (fun _=>v) (F s) (F' s)
    I K hI hK pr ((VisitTerminalRowMarkMoments.idFour mom).mono_exponent (by norm_num)) hk reads (cap s hs)
  let I₀:=Icc (1/32:ℝ) (1/16)
  have mf:∀t∈I₀,Measurable (f t):=fun t ht=>(source t ht).2.2.1.continuous.measurable
  have df:∀t∈I₀,∀z,DifferentiableAt ℝ (fun u=>f u z) t:=fun t ht=>(source t ht).2.2.2.2.1
  let drop₀ := (V0903TimePhysicalDrop.keep (d:=d) (m:=m+1)).symm
  let drop₁ := (V0903TimePhysicalDrop.projected (d:=d) (m:=m+1)).symm
  have mF:Measurable (fun w:Ici (10:ℝ)×A₀=>F s w.1.val w.2):=by
    dsimp only [F]
    exact fixed_normalized_borel (d:=d) (m:=m) (Y:=A₀) (Z:=ArraySpace (m+1) d)
      I₀ f mf df η α i 1 0 volume drop₀ drop₀.continuous.measurable s sc
  let : SFinite (vol d (m+1)) :=
    inferInstanceAs (SFinite ((volume : Measure X).prod (volume : Measure (ArraySpace (m+1) d))))
  have mF':Measurable (fun w:Ici (10:ℝ)×A₁=>F' s w.1.val w.2):=by
    dsimp only [F']
    exact fixed_normalized_borel (d:=d) (m:=m) (Y:=A₁) (Z:=State d (m+1))
      I₀ f mf df η α i (1/2) (fst ℝ X (ArraySpace (m+1) d))
      (vol d (m+1)) drop₁ drop₁.continuous.measurable s sc
  have hr₀:=V0903OriginalReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  have mg:Measurable g:=(hr₀.2.1.continuous.measurable.comp measurable_fst).mul (VisitComplementDensity.stdDensity_contDiff.continuous.measurable.comp measurable_snd)
  have hr₁:=V0903OriginalReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode (r:=1) zero_lt_one le_rfl
  have mq:Measurable q:=by simpa only [one_pow] using hr₁.2.1.continuous.measurable
  refine ⟨?sign,?kl,?fub⟩
  case kl =>
    simpa only [loss,V0903ClockPhysicalReadSame.kept,V0903ClockPhysicalReadSame.moved,after_eq] using sheared.2.2.1
  case fub =>
    let P:=bracketMeasure D.L
    let :IsProbabilityMeasure P:=VisitBracketProbability.bracket_probability hL
    have upper (p:ℝ)(hp:p∈Ioc 10 (endPoint D.L)):|pre s p-post s p|≤2*Bpos+5*Rg:=by
      obtain ⟨l0,l1⟩:=reads p hp.1.le
      have id₂:MemLp (_root_.id:State d (m+1)→State d (m+1)) 2 (μ s):=
        (VisitTerminalRowMarkMoments.idFour mom).mono_exponent (by norm_num)
      have zr:=V0903OriginalReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
      let z₀:=pairDensity (E:=X) (density prior (r^2))
      have pz:∀y,0<z₀ y:=(VisitTerminalBetaTameLogGradient.actual z₀ zr.1).1
      have zf:=HeatEquation.gaussian_density_contDiff_pos prior zero_lt_one
      have w₀:=rBound s sc p hp (Y:=A₁) ν₀ (ContinuousLinearMap.id ℝ A₀) (fun _=>rfl) (fun _=>rfl) z₀ (F s p) zr.2.1 pz pr lf cf pf id₂ l0.1 l0.2
      have wx:=rBound s sc p hp (Y:=X) ν A (fun _=>rfl) (fun v=>by change ((0:X)+(1/2:ℝ) • (0:X),v)=_;simp)
        (density prior 1) (F' s p) zf.1 zf.2 pr lf cf pf id₂ l1.1 l1.2
      have prices:=sheared.2.2.2 p hp
      apply V0903TimeUniformPair.actual (Z s) (T s p) (T s p).continuous.measurable A ν₀ ν (F s p) g (F' s p) q
        yinj ninj oinj (inl ℝ X X) (inr ℝ X X) (1/2) l0.1 l0.2 l1.1 l1.2 pB (V0903TimeUniformNormal.scalar hp.1.le).2.1
      · exact prices.2
      · exact prices.1
      · exact w₀
      · exact wx
    exact (lintegral_mono_ae ((V0903TimeJointDomain.precision_support D.L).mono (fun p hp=>ENNReal.ofReal_le_ofReal (upper p hp)))).trans
      (by change (∫⁻_,ENNReal.ofReal (2*Bpos+5*Rg) ∂P)≤_;simp)

  let Tape := (State d (m+1)×X)×X
  let erow := fun u=>VisitTerminalPaddedFrame.act (η u)
  let nrow := fun u=>VisitTerminalPaddedFrame.ncol (η u) i
  let zrow := VisitTerminalOriginalPhaseVectors.momentum (f s) (VisitTerminalPaddedFrame.ldir (η s))
  let Vrow := VisitChartDivergence.push C (full k₁ (c s) (deriv c s))
  let Rrow := fun y=>V0903ClockRemainderPacking.pad ((Vrow y).2-VisitArrayConditioning.lift (deriv c s) (zrow y))
  let Erow := fun y=>V0903ClockBodyTensor.pack (fun j=>VisitTerminalOriginalPhaseVectors.momentum (f s)
    (VisitTerminalPaddedFrame.init j) y-inner ℝ (VisitTerminalPaddedFrame.init j) (erow s) • zrow y)
  let G₀ : ℝ→Tape→X := fun _ z=>V0903ClockRemainderSpare.yrow (η s) i Rrow Erow z.1.1
  let G₁ : ℝ→Tape→X := fun _ z=>V0903ClockRemainderSpare.nrow (η s) i (deriv nrow s) Rrow Erow z.1.1
  let G₂ : ℝ→Tape→X := fun p z=>V0903ClockRemainderSpare.orow (η s) (deriv erow s) p Rrow Erow z.1.1
  let err := fun p=>deriv (loss p) s-(1/2:ℝ)*(pre s p-post s p)
  let Cpos : ℝ≥0∞ := ENNReal.ofReal ((13+3*t)*exp 2)*Jₛ s
  let Cnor : ℝ≥0∞ := ENNReal.ofReal (2*(1+endPoint D.L)^2)*
    (ENNReal.ofReal (1/2)*Mₛ s+ENNReal.ofReal (exp 2)*Jₛ s)+e
  let Crow : ℝ≥0∞ := ENNReal.ofReal (60*exp 2)*Jₛ s
  let : SFinite ν₀ := by dsimp only [ν₀,ν];infer_instance
  let : IsProbabilityMeasure (Z s) := by dsimp only [Z,γ];infer_instance
  refine V0903TimeSignedReceiver.actual (Z:=Tape) (U:=A₀) (V:=A₁) (d:=d)
    (Z s) (fun p (z:Tape)=>T s p z) (fun p=>(T s p).continuous.measurable) A ν₀ ν (F s) (F' s) g q mg mq mF mF'
    G₀ G₁ G₂ yinj ninj oinj (inl ℝ X X) (inr ℝ X X) (1/2) D.L err Cpos Cnor Crow
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact reads
  · intro p hp
    obtain ⟨g₀,g₁,g₂⟩ := (sign s si p hp).2.1
    refine ⟨?_,?_,?_⟩
    · dsimp only [G₀,Rrow,Erow,Vrow,zrow,erow]
      with_reducible exact g₀
    · dsimp only [G₁,Rrow,Erow,Vrow,zrow,nrow,erow]
      with_reducible exact g₁
    · dsimp only [G₂,Rrow,Erow,Vrow,zrow,erow]
      with_reducible exact g₂
  · intro p hp
    have dsigned:=(sign s si p hp).2.2.deriv
    change deriv (loss p) s=(1/2:ℝ)*(pre s p-post s p)+_ at dsigned
    dsimp only [err,G₀,G₁,G₂,Rrow,Erow,Vrow,zrow,nrow,erow]
    rw [dsigned]
    ring
  · simpa only [Cpos,after_eq] using sheared.2.1
  · exact norms
  · dsimp only [G₀,G₁,G₂,Rrow,Erow,Vrow,zrow,nrow,erow]
    exact rows
end
end ColdStartV13.V0903TimeDataBudget
#assert_standard_axioms ColdStartV13.V0903TimeDataBudget.actual
