import ColdStartV13.VisitTerminalOriginalPhaseVectors
import ColdStartV13.VisitTerminalTrueCurvaturePrice
import ColdStartV13.VisitTerminalBracketEndpointBudget
namespace ColdStartV13.VisitTerminalEndpointUpperBudget
open Set Real Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum position)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot hessianRoot_continuous)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitPrecisionAverage
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitTerminalBracketEndpointBudget (bracket_eq upper_shift)
open ColdStartV13.VisitTerminalCalibratedDirect (hi)
open ColdStartV13.VisitTerminalPricedMeasurable (squared contraction)
open scoped ENNReal NNReal ContDiff ProbabilityTheory MeasureTheory Gradient
noncomputable section
set_option maxHeartbeats 1300000

/-- All finite shifted upper mark costs in the actual original B_(p+2)
experiment, with the same original position and physical momenta. The
crude cap is imposed only through p⋆+4 as in the native endpoint argument. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (_hμ:μ=densityLaw (vol d (m+1)) f)(h4:fourth μ f≠⊤)(L₀:ℕ)(hL₀:1≤L₀)
    (η:Fin m→ℝ)(J:Space d→ℝ)(hJ:ContDiff ℝ 4 J)
    (jPSD:∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z){K₀:NNReal}(hJK:LipschitzWith K₀ (gradient J))
    {a₀ S₀:ℝ}(na:0≤a₀)(ha₀:a₀≤1)(hS₀:1≤S₀)
    (hK:∀y,‖hessianRoot J (hJ.of_le (by norm_num)) y‖≤sqrt a₀):
    let X:=Space d
    let y:=fun z:State d (m+1)=>z.1
    let rows₀:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let S₁:=fun z:State d (m+1)=>peek (Fin.last m) z
    let U:=position f J
    let Z₀:=momentum f (ldir η)
    let F₀:=momentum f (act η-ldir η)
    let Hess:=hessianRoot J (hJ.of_le (by norm_num))
    let upper:=ColdStartV13.VisitTerminalTrueCurvaturePrice.upper μ y rows₀ S₁
    let HZ:=VisitTerminalTrueCurvaturePrice.marked y Hess Z₀
    let _γ:=stdGaussian X
    let expSmall:=(2:ℝ)^(-4*(L₀:ℝ))
    let iStar:=expSmall*S₀
    let Jcost:=average L₀ (fun p=>upper U η p+upper F₀ η p)+iStar
    let Kcost:=average L₀ (upper HZ η)+iStar
    (∀p∈Icc (10:ℝ) (endPoint L₀+4),upper U η p+upper F₀ η p+2*upper HZ η p+
      3*a₀*upper F₀ η p+expSmall≤(2:ℝ)^(20*(L₀:ℝ))*S₀) →
    let P:=bracketMeasure L₀
    let Up:=upper U η
    let Fp:=upper F₀ η
    let Hp:=upper HZ η
    let Gp:=fun p=>Up p+2*Hp p+3*a₀*Fp p
    let Fplus:=fun p=>Fp (p+2)
    let Gplus:=fun p=>Gp (p+2)
    Measurable Up ∧ Measurable Fp ∧ Measurable Hp ∧ Measurable Gp ∧
    Integrable Up P ∧ Integrable Fp P ∧ Integrable Hp P ∧ Integrable Fplus P ∧ Integrable Gplus P ∧
    (∀p,0≤Fp p) ∧ (∀p,0≤Gp p) ∧
    ((∫p,Fplus p ∂P)≤exp 2*Jcost) ∧ ((∫p,Gplus p ∂P)≤exp 2*(4*Jcost+2*Kcost)) ∧
    ((0:ℝ)≤Jcost) ∧ ((0:ℝ)≤Kcost) ∧ (iStar≤Jcost) ∧
    (∀p∈Icc (10:ℝ) (endPoint L₀+4),Fp p≤(2:ℝ)^(20*(L₀:ℝ))*S₀ ∧
      Gp p+expSmall≤(2:ℝ)^(20*(L₀:ℝ))*S₀) :=by
  intro X y rows₀ S₁ U Z₀ F₀ Hess upper HZ γ expSmall iStar Jcost Kcost crude
  have hLR:1≤(L₀:ℝ):=by exact_mod_cast hL₀
  let P:=bracketMeasure L₀
  let _:IsProbabilityMeasure P:=VisitMixedBracketTail.bracket_probability hLR
  have nε:(0:ℝ)≤expSmall:=by dsimp [expSmall];positivity
  have nS:(0:ℝ)≤S₀:=zero_le_one.trans hS₀
  have ni:(0:ℝ)≤ iStar:=by
    change (0:ℝ)≤expSmall*S₀
    exact mul_nonneg nε nS
  let Aᵣ:=∫x,‖U x‖^2 ∂μ
  let Fᵣ:=∫x,‖F₀ x‖^2 ∂μ
  let Kᵣ:=∫x,‖HZ x‖^2 ∂μ
  let cap₀:=(2:ℝ)^(20*(L₀:ℝ))*S₀
  let support:=Icc (10:ℝ) (endPoint L₀+4)
  have hP:∀ᵐ p∂P,p∈Ioc (10:ℝ) (endPoint L₀):=by
    have hc: P ≪ (volume:Measure ℝ).restrict (Ioc (10:ℝ) (endPoint L₀)):=by
      unfold P bracketMeasure
      exact withDensity_absolutelyContinuous _ _
    exact hc.ae_le (ae_restrict_mem measurableSet_Ioc)
  obtain ⟨phase,_,_,cU,U4⟩:=VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ h4 J hJK
  have U2:MemLp U 2 μ:=U4.mono_exponent (by norm_num)
  have Z2:MemLp Z₀ 2 μ:=((phase (ldir η)).2).mono_exponent (by norm_num)
  have F2:MemLp F₀ 2 μ:=((phase (act η-ldir η)).2).mono_exponent (by norm_num)
  have cF:Continuous F₀:=(phase (act η-ldir η)).1
  have mY:Measurable y:=measurable_fst
  have mRows:Measurable rows₀:=by
    apply Measurable.of_eval
    intro j
    exact (peek j.castSucc).continuous.measurable
  have mS₁:Measurable S₁:=(peek (Fin.last m)).continuous.measurable
  have mHi:=VisitTerminalCalibratedDirect.measurable_hi y mY rows₀ mRows S₁ mS₁ η
  have mHess:StronglyMeasurable Hess:=(hessianRoot_continuous J (hJ.of_le (by norm_num)) jPSD).stronglyMeasurable
  have mHZ:Measurable HZ:=VisitTerminalTrueCurvaturePrice.meas y mY Hess mHess Z₀ (phase (ldir η)).1.measurable
  have HZ2:MemLp HZ 2 μ:=VisitTerminalThreeMarkBudget.weighted_mem μ y mY Hess mHess _ hK Z₀ (phase (ldir η)).1.measurable Z2
  have upperM (G:State d (m+1)→X)(mG:Measurable G)(iG:MemLp G 2 μ):Measurable (upper G η):=
    squared (μ.prod γ) _ mHi (G ∘ Prod.fst) (mG.comp measurable_fst)
      ((iG.comp_fst γ).integrable (by norm_num))
  have upper0 (G:State d (m+1)→X)(p:ℝ):0≤upper G η p:=integral_nonneg fun _=>sq_nonneg _
  have upperB (G:State d (m+1)→X)(p:ℝ)(iG:MemLp G 2 μ):
      upper G η p≤∫x,‖G x‖^2 ∂μ:=by
    refine (contraction (μ.prod γ) (hi y rows₀ S₁ η p)
      (mHi.comp measurable_prodMk_left) (G ∘ Prod.fst) (iG.comp_fst γ)).trans_eq ?_
    exact (integral_fun_fst (μ:=μ) (ν:=γ) (fun x=>‖G x‖^2)).trans (by simp)
  let Up:=upper U η
  let Fp:=upper F₀ η
  let Hp:=upper HZ η
  let Gp:=fun p=>Up p+2*Hp p+3*a₀*Fp p
  let Fplus:=fun p=>Fp (p+2)
  let Gplus:=fun p=>Gp (p+2)
  have mUp:Measurable Up:=upperM U cU.measurable U2
  have mFp:Measurable Fp:=upperM F₀ cF.measurable F2
  have mHp:Measurable Hp:=upperM HZ mHZ HZ2
  have mGp:Measurable Gp:=(mUp.add (mHp.const_mul 2)).add (mFp.const_mul (3*a₀))
  have nGp(p:ℝ):0≤Gp p:=add_nonneg
    (add_nonneg (upper0 U p) (mul_nonneg (by norm_num) (upper0 HZ p)))
    (mul_nonneg (by positivity) (upper0 F₀ p))
  have fB(p:ℝ)(hp:p∈support):Fp p≤cap₀:=by
    have hC:Up p+Fp p+2*Hp p+3*a₀*Fp p+expSmall≤cap₀:=crude p hp
    nlinarith only [hC,upper0 U p,upper0 F₀ p,upper0 HZ p,nε,mul_nonneg na (upper0 F₀ p)]
  have gB(p:ℝ)(hp:p∈support):Gp p+expSmall≤cap₀:=by
    have hC:Up p+Fp p+2*Hp p+3*a₀*Fp p+expSmall≤cap₀:=crude p hp
    dsimp only [Gp]
    linarith only [hC,upper0 F₀ p]
  have gB₀(p:ℝ)(hp:p∈support):Gp p≤cap₀:=(le_add_of_nonneg_right nε).trans (gB p hp)
  have Graw(p:ℝ):Gp p≤Aᵣ+2*Kᵣ+3*a₀*Fᵣ:=
    add_le_add (add_le_add (upperB U p U2)
      (mul_le_mul_of_nonneg_left (upperB HZ p HZ2) (by norm_num))) 
      (mul_le_mul_of_nonneg_left (upperB F₀ p F2) (by positivity))
  have intM(G:ℝ→ℝ)(hG:Measurable G)(nn:∀p,0≤G p){B':ℝ}(hK:∀p,G p≤B'):Integrable G P:=
    Integrable.of_bound hG.aestronglyMeasurable B' (ae_of_all _ (fun p=>by rw [Real.norm_of_nonneg (nn p)];exact hK p))
  have iUp:Integrable Up P:=intM Up mUp (upper0 U) (fun p=>upperB U p U2)
  have iFp:Integrable Fp P:=intM Fp mFp (upper0 F₀) (fun p=>upperB F₀ p F2)
  have iHp:Integrable Hp P:=intM Hp mHp (upper0 HZ) (fun p=>upperB HZ p HZ2)
  have iFplus:Integrable Fplus P:=intM _ (mFp.comp (measurable_id.add_const 2)) (fun p=>upper0 F₀ _) (fun p=>upperB F₀ (p+2) F2)
  have iGplus:Integrable Gplus P:=intM _ (mGp.comp (measurable_id.add_const 2)) (fun p=>nGp _) (fun p=>Graw (p+2))
  have transBound (G:ℝ→ℝ)(hG:Measurable G)(nn:∀p,0≤G p)(hK:∀p∈support,G p≤cap₀):
      (∫p,G (p+2) ∂P)≤exp 2*((∫p,G p ∂P)+iStar):=by
    let G' := support.indicator G
    have mg:Measurable G':=hG.indicator measurableSet_Icc
    have ng(p:ℝ):0≤G' p:=indicator_nonneg (fun p _=>nn p) p
    have bg(p:ℝ):G' p≤cap₀:=by
      by_cases hp:p∈support
      · simpa only [G',indicator_of_mem hp] using hK p hp
      · simp only [G',indicator_of_notMem hp]
        positivity
    have eg:∀ᵐ p∂P,G' p=G p:=hP.mono (fun p hp=>by
      have hmem:p∈support:=⟨hp.1.le,by linarith only [hp.2]⟩
      exact indicator_of_mem hmem G)
    have es:∀ᵐ p∂P,G' (p+2)=G (p+2):=hP.mono (fun p hp=>by
      have hmem:p+2∈support:=⟨by linarith only [hp.1],by linarith only [hp.2]⟩
      exact indicator_of_mem hmem G)
    have shift:=upper_shift hLR (by linarith) G' mg ng bg
    rwa [integral_congr_ae es,integral_congr_ae eg] at shift
  have eJ:Jcost=(∫p,Up p ∂P)+(∫p,Fp p ∂P)+iStar:=by
    change average L₀ (fun p=>Up p+Fp p)+iStar=_
    rw [←bracket_eq hLR,integral_add iUp iFp]
  have eK:Kcost=(∫p,Hp p ∂P)+iStar:=by change average L₀ Hp+iStar=_;rw [←bracket_eq hLR]
  have nUi:0≤∫p,Up p ∂P:=integral_nonneg (upper0 U)
  have nFi:0≤∫p,Fp p ∂P:=integral_nonneg (upper0 F₀)
  have nHi:0≤∫p,Hp p ∂P:=integral_nonneg (upper0 HZ)
  have nJ:0≤Jcost:=by rw [eJ];positivity
  have nK:0≤Kcost:=by rw [eK];positivity
  have fs:(∫p,Fplus p ∂P)≤exp 2*Jcost:=by
    refine (transBound Fp mFp (upper0 F₀) fB).trans ?_
    apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
    rw [eJ]
    linarith
  have gs:(∫p,Gplus p ∂P)≤exp 2*(4*Jcost+2*Kcost):=by
    refine (transBound Gp mGp nGp gB₀).trans ?_
    apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
    have eq:(∫p,Gp p ∂P)=(∫p,Up p ∂P)+2*(∫p,Hp p ∂P)+3*a₀*(∫p,Fp p ∂P):=by
      have it:Integrable (fun p:ℝ=>2*Hp p) P:=iHp.const_mul 2
      have ie:Integrable (fun p:ℝ=>Up p+2*Hp p) P:=iUp.add it
      have ib:Integrable (fun p:ℝ=>3*a₀*Fp p) P:=iFp.const_mul (3*a₀)
      calc
        _ = (∫p,Up p+2*Hp p ∂P)+(∫p,3*a₀*Fp p ∂P):=
          integral_add (f:=fun p:ℝ=>Up p+2*Hp p) (g:=fun p:ℝ=>3*a₀*Fp p) ie ib
        _ = (∫p,Up p ∂P)+(∫p,2*Hp p ∂P)+(∫p,3*a₀*Fp p ∂P):=by
          rw [integral_add (f:=Up) (g:=fun p:ℝ=>2*Hp p) iUp it]
        _ = _:=by rw [integral_const_mul,integral_const_mul]
    rw [eq,eJ,eK]
    nlinarith only [ni,nUi,nFi,nHi,mul_le_mul_of_nonneg_right ha₀ nFi]
  exact ⟨mUp,mFp,mHp,mGp,iUp,iFp,iHp,iFplus,iGplus,(upper0 F₀),nGp,fs,gs,nJ,nK,
    (by rw [eJ];linarith),fun p hp=>⟨fB p hp,gB p hp⟩⟩
end
end ColdStartV13.VisitTerminalEndpointUpperBudget
#print axioms ColdStartV13.VisitTerminalEndpointUpperBudget.actual
