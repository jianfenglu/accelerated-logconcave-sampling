import ColdStartV13.VisitTerminalOriginalPhaseVectors
import ColdStartV13.VisitTerminalDirectRawBasisLaw
import ColdStartV13.VisitTerminalSignedPrecisionFields
import ColdStartV13.VisitTerminalNativeUpperReadFields
import ColdStartV13.VisitTerminalBracketEndpointBudget
import ColdStartV13.VisitTerminalTrueCurvaturePrice
namespace ColdStartV13.VisitTerminalActualCappedDirectBudget
open Set Real Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var post)
open ColdStartV13.VisitTerminalPairedRow (dens)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum position)
open ColdStartV13.VisitTerminalOriginalMarks (pos raw)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.VisitPrecisionAverage
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitTerminalBracketEndpointBudget (bracket_eq)
open ColdStartV13.VisitTerminalCalibratedDirect (hi lo rate energy)
open ColdStartV13.VisitTerminalPricedMeasurable (squared contraction)
open ColdStartV13.VisitTerminalCappedBracket (cut)
open scoped ENNReal NNReal ContDiff ProbabilityTheory MeasureTheory RealInnerProductSpace Gradient
noncomputable section
set_option maxHeartbeats 1550000

/-- The original direct part of the one-noisy-row derivative at fixed h.
The posterior pair is measured under the true joint law, and zero only
outside the literal admissible precision cutoff. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)(h4:fourth μ f≠⊤)
    (L₀:ℕ)(hL₀:1≤L₀)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    (J:Space d→ℝ){K₀:NNReal}(hJK:LipschitzWith K₀ (gradient J))
    {h S₀:ℝ}(hh:h∈Ioc (0:ℝ) (1/10))(hS₀:0≤S₀):
    let X:=Space d
    let γ:=stdGaussian X
    let τ:=μ.prod γ
    let _ν:=τ.prod γ
    let χ:=(rho η)⁻¹^2
    let y:=fun z:State d (m+1)=>z.1
    let rows₀:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let S₁:=fun z:State d (m+1)=>peek (Fin.last m) z
    let U:=position f J
    let F₀:=momentum f (act η-ldir η)
    let upper:=ColdStartV13.VisitTerminalTrueCurvaturePrice.upper μ y rows₀ S₁
    let Up:=upper U η
    let Fp:=upper F₀ η
    let Jcost:=average L₀ (fun p=>Up p+Fp p)+(2:ℝ)^(-4*(L₀:ℝ))*S₀
    (∀p∈Icc (10:ℝ) (endPoint L₀+2),Up p+Fp p≤(2:ℝ)^(20*(L₀:ℝ))*S₀) →
    let S:=side (d:=d) (ncol η i)
    let R:=pair (d:=d) (act η) (ldir η)
    let κ:=condDistrib id S τ
    let refLaw:=(τ.map S).prod (volume:Measure X)
    let u:=fun j (q:Z m d)=>pos f (std (I:=Fin d) j) (fun y=>fderiv ℝ J y (std j)) q.1
    let w:=fun j (q:Z m d)=>raw f (act η-ldir η) (std (I:=Fin d) j) q.1
    let direct:=fun hp:ℝ×ℝ=>∫q,∑j:Fin d,dens (κ q.1) R (gain hp.2) χ hp.2 hp.1 q.2*
      (post (κ q.1) R (gain hp.2) χ hp.2 hp.1 q.2 (u j)*
        post (κ q.1) R (gain hp.2) χ hp.2 hp.1 q.2 (w j)) ∂refLaw
    let P:=bracketMeasure L₀
    let W:=fun p:ℝ=>if h<1/p then |direct (h,p)| else 0
    Integrable W P ∧ (∫p,W p ∂P)≤exp 2*Jcost:=by
  intro X γ τ ν χ y rows₀ S₁ U F₀ upper Up Fp Jcost crude S R κ refLaw u w direct P W
  have hLR:1≤(L₀:ℝ):=by exact_mod_cast hL₀
  let _:IsProbabilityMeasure P:=VisitMixedBracketTail.bracket_probability hLR
  have hP:∀ᵐ p∂P,p∈Ioc (10:ℝ) (endPoint L₀):=by
    have hc:P ≪ (volume:Measure ℝ).restrict (Ioc (10:ℝ) (endPoint L₀)):=by
      unfold P bracketMeasure
      exact withDensity_absolutelyContinuous _ _
    exact hc.ae_le (ae_restrict_mem measurableSet_Ioc)
  let Aᵣ:=∫x,‖U x‖^2 ∂μ
  let Fᵣ:=∫x,‖F₀ x‖^2 ∂μ
  have nAr:0≤Aᵣ:=integral_nonneg fun _=>sq_nonneg _
  have nFr:0≤Fᵣ:=integral_nonneg fun _=>sq_nonneg _
  obtain ⟨phase,_,_,cU,U4⟩:=VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ h4 J hJK
  have U2:MemLp U 2 μ:=U4.mono_exponent (by norm_num)
  have F2:MemLp F₀ 2 μ:=((phase (act η-ldir η)).2).mono_exponent (by norm_num)
  have cF:Continuous F₀:=(phase (act η-ldir η)).1
  let _:IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S τ))
  let P₀:=τ.map S
  let _:IsProbabilityMeasure P₀:=(Measure.isProbabilityMeasure_map_iff S.continuous.measurable.aemeasurable).2 inferInstance
  have mY:Measurable y:=measurable_fst
  have mRows:Measurable rows₀:=by
    apply Measurable.of_eval
    intro j
    exact (peek j.castSucc).continuous.measurable
  have mS₁:Measurable S₁:=(peek (Fin.last m)).continuous.measurable
  have mHi:=VisitTerminalCalibratedDirect.measurable_hi y mY rows₀ mRows S₁ mS₁ η
  have upperM (G:State d (m+1)→X)(mG:Measurable G)(iG:MemLp G 2 μ):Measurable (upper G η):=
    squared (μ.prod γ) _ mHi (G ∘ Prod.fst) (mG.comp measurable_fst)
      ((iG.comp_fst γ).integrable (by norm_num))
  have mUp:Measurable Up:=upperM U cU.measurable U2
  have mFp:Measurable Fp:=upperM F₀ cF.measurable F2
  have uB(j:Fin d)(q:Z m d):⟪U q.1,std j⟫_ℝ=u j q:=by
    dsimp only [U,u]
    rw [VisitTerminalOriginalPhaseVectors.position_test]
    have eq(y:X):⟪gradient J y,std j⟫_ℝ=fderiv ℝ J y (std j):=toDual_symm_apply
    simp only [eq]
  have wB(j:Fin d)(q:Z m d):⟪F₀ q.1,std j⟫_ℝ=w j q:=
    VisitTerminalOriginalPhaseVectors.momentum_test f (act η-ldir η) q.1 (std j)
  have mu(j:Fin d):Measurable (u j):=by
    have e:(fun q:Z m d=>⟪U q.1,std (I:=Fin d) j⟫_ℝ)=u j:=funext fun q=>uB j q
    have c:Continuous (fun q:Z m d=>U q.1):=cU.comp continuous_fst
    have c₀:Continuous (fun _ : Z m d=>std (I:=Fin d) j):=continuous_const
    exact e ▸ (c.inner c₀).measurable
  have mw(j:Fin d):Measurable (w j):=by
    have e:(fun q:Z m d=>⟪F₀ q.1,std (I:=Fin d) j⟫_ℝ)=w j:=funext fun q=>wB j q
    have c:Continuous (fun q:Z m d=>F₀ q.1):=cF.comp continuous_fst
    have c₀:Continuous (fun _ : Z m d=>std (I:=Fin d) j):=continuous_const
    exact e ▸ (c.inner c₀).measurable
  have mGain:Measurable gain:=by unfold gain;fun_prop
  obtain ⟨_,mdirect,_⟩:=VisitTerminalSignedPrecisionFields.actual P₀ κ R R.continuous.measurable
    gain mGain χ u (fun (_:Fin d) (_:Z m d)=>0) w mu (fun _=>measurable_const) mw
  have mAbsW:Measurable (fun p:ℝ=>|direct (h,p)|):=
    continuous_abs.measurable.comp (mdirect.comp (measurable_const.prodMk measurable_id))
  have mW:Measurable W:=mAbsW.piecewise
    (measurableSet_lt measurable_const (measurable_const.div measurable_id)) measurable_const
  let Q:=rate μ y rows₀ S₁ U F₀ η i h
  have mLo:=VisitTerminalCalibratedDirect.measurable_lo y mY rows₀ mRows S₁ mS₁ η i h
  have mQ:Measurable Q:=VisitTerminalPricedMeasurable.pair ν _ mLo _ _
    ((cU.measurable.comp measurable_fst).comp measurable_fst)
    ((cF.measurable.comp measurable_fst).comp measurable_fst)
    (((U2.comp_fst γ).comp_fst γ).integrable (by norm_num))
    (((F2.comp_fst γ).comp_fst γ).integrable (by norm_num))
  let qc:=Aᵣ+Fᵣ
  have normRead(G:State d (m+1)→X):
      (∫q:Z m d×X,‖G q.1.1‖^2 ∂ν)=∫z,‖G z‖^2 ∂μ:=by
    calc
      _ = ∫q:Z m d,‖G q.1‖^2 ∂τ:=by
        change (∫q:Z m d×X,‖G q.1.1‖^2 ∂τ.prod γ)=_
        rw [integral_fun_fst (μ:=τ) (ν:=γ) (fun q:Z m d=>‖G q.1‖^2),probReal_univ,one_smul]
      _ = _:=by
        change (∫q:Z m d,‖G q.1‖^2 ∂μ.prod γ)=_
        rw [integral_fun_fst (μ:=μ) (ν:=γ) (fun q:State d (m+1)=>‖G q‖^2),probReal_univ,one_smul]
  have hQall(p:ℝ):Q p≤qc:=(VisitTerminalCalibratedDirect.paired ν _ (mLo.comp measurable_prodMk_left)
    _ _ ((U2.comp_fst γ).comp_fst γ) ((F2.comp_fst γ).comp_fst γ)).trans (by
      have uB:=contraction ν (lo y rows₀ S₁ η i h p) (mLo.comp measurable_prodMk_left)
        (fun q:Z m d×X=>U q.1.1) ((U2.comp_fst γ).comp_fst γ)
      have fB:=contraction ν (lo y rows₀ S₁ η i h p) (mLo.comp measurable_prodMk_left)
        (fun q:Z m d×X=>F₀ q.1.1) ((F2.comp_fst γ).comp_fst γ)
      exact add_le_add (uB.trans_eq (normRead U)) (fB.trans_eq (normRead F₀)))
  have eW:∀ᵐ p∂P,0≤W p ∧ W p≤cut h Q p ∧ cut h Q p≤qc:=by
    filter_upwards [hP] with p hp
    have pp:0<p:=by linarith [hp.1]
    by_cases hl:h<1/p
    · have hl':p≤1/h:=(le_div_iff₀ hh.1).2 (by nlinarith only [(lt_div_iff₀ pp).1 hl])
      have hCap:h*(p+2)≤3/2:=by nlinarith only [(lt_div_iff₀ pp).1 hl,hh.2]
      obtain ⟨_,_,_,_,_,_,hχ,hχ'⟩:=dirs η i hη
      have hV:0<var (gain p) χ p h:=mul_pos (sq_pos_of_pos (VisitTerminalJointFactor.gain_pos pp))
        (VisitTerminalJointFactor.usable hχ hχ' hh.1.le hh.2 hp.1.le hCap)
      let U':Z m d→X:=U ∘ Prod.fst
      let F':Z m d→X:=F₀ ∘ Prod.fst
      let O:=fun q:Z m d×X=>(S q.1,VisitTerminalMarkedBayes.center (gain p) h (R q.1)+
        sqrt (var (gain p) χ p h) • q.2)
      let coarse:=∫z,⟪ν[U' ∘ Prod.fst|MeasurableSpace.comap O inferInstance] z,
        ν[F' ∘ Prod.fst|MeasurableSpace.comap O inferInstance] z⟫_ℝ ∂ν
      let basis:=∫q,∑j:Fin d,dens (κ q.1) R (gain p) χ p h q.2*
        (post (κ q.1) R (gain p) χ p h q.2 (fun x=>⟪U' x,std j⟫_ℝ)*
          post (κ q.1) R (gain p) χ p h q.2 (fun x=>⟪F' x,std j⟫_ℝ)) ∂refLaw
      have original:basis=coarse:=VisitTerminalDirectRawBasisLaw.actual τ S S.continuous.measurable R
        R.continuous.measurable hV (std (I:=Fin d)) U' F'
        (cU.measurable.comp measurable_fst) (cF.measurable.comp measurable_fst)
        (U2.comp_fst γ) (F2.comp_fst γ)
      have sameBasis:basis=direct (h,p):=by
        dsimp only [basis,direct,U',F',Function.comp_apply]
        simp only [uB,wB]
      have eqO:lo y rows₀ S₁ η i h p=O:=(funext (VisitTerminalOriginalReadSameLo.actual η i h p)).symm
      have sameRate:Q p=|coarse|:=by
        change VisitTerminalCalibratedDirect.impulsePair ν (lo y rows₀ S₁ η i h p)
          (fun z:Z m d×X=>U z.1.1) (fun z:Z m d×X=>F₀ z.1.1)=|coarse|
        rw [eqO]
        rfl
      have eqD:|direct (h,p)|=Q p:=(congrArg abs (sameBasis.symm.trans original)).trans sameRate.symm
      rw [show W p=|direct (h,p)| by simp only [W,ite_eq_left hl],eqD,show cut h Q p=Q p by simp only [cut,ite_eq_left hl']]
      exact ⟨abs_nonneg _,le_rfl,hQall p⟩
    · have q0:0≤Q p:=abs_nonneg _
      have c0:0≤qc:=add_nonneg nAr nFr
      have zeroW:W p=0:=by simp only [W,ite_eq_right hl]
      rw [zeroW]
      unfold cut
      split
      · exact ⟨le_rfl,q0,hQall p⟩
      · exact ⟨le_rfl,le_rfl,c0⟩
  have iQ:Integrable (cut h Q) P:=
    Integrable.of_bound (VisitTerminalCappedBracket.cut_meas h mQ).aestronglyMeasurable qc
      (eW.mono fun p hp=>by
        have ncut:0≤cut h Q p:=hp.1.trans hp.2.1
        rw [Real.norm_of_nonneg ncut]
        exact hp.2.2)
  have iW:Integrable W P:=iQ.mono' mW.aestronglyMeasurable
    (eW.mono fun p hp=>by rw [Real.norm_of_nonneg hp.1];exact hp.2.1)
  refine ⟨iW,(integral_mono_ae iW iQ (eW.mono fun _ hp=>hp.2.1)).trans ?_⟩
  have directB:=VisitTerminalCalibratedDirect.native μ y mY rows₀ mRows S₁ U F₀ mS₁
    cU.measurable cF.measurable U2 F2 η i hη hLR hS₀ hh.1 hh.2 mQ (mUp.add mFp) crude
  have eEnergy:energy μ y rows₀ S₁ U F₀ η=(fun p=>Up p+Fp p):=rfl
  simpa only [eEnergy,←bracket_eq hLR,Jcost,Q,P] using directB
end
end ColdStartV13.VisitTerminalActualCappedDirectBudget
#print axioms ColdStartV13.VisitTerminalActualCappedDirectBudget.actual
