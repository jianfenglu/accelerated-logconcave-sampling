import ColdStartV13.VisitTerminalActualLiveMixedWindow
import ColdStartV13.VisitTerminalSplitBracketFTC
import ColdStartV13.VisitTerminalVectorWholeEndpointFTC
import ColdStartV13.VisitTerminalSignedPrecisionFields
import ColdStartV13.VisitTerminalEndpointUpperBudget
import ColdStartV13.VisitTerminalActualCappedDirectBudget
namespace ColdStartV13.VisitTerminalActualNoisyMomentumEndpoint
open Set Real Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalFixedNPhysicalRead ColdStartV13.VisitTerminalActualCompactGain
open ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum position absolute)
open ColdStartV13.VisitTerminalOriginalSideOrder (order)
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity_pos)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot hessianRoot_continuous)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal NNReal ContDiff ProbabilityTheory MeasureTheory Gradient RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1550000

open ColdStartV13.VisitTerminalOriginalMarks (pos raw)
open ColdStartV13.VisitTerminalPairedRow (dens)
open ColdStartV13.VisitTerminalRowLikelihood (post)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitMatrixEntropyEndpoints (dimension)
open ColdStartV13.VisitGeneralMixedNormalize (price)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.VisitRetainedOUProjection (retainedLower)
open ColdStartV13.VisitTerminalWindowTotalize (clip clip_eq)

open ColdStartV13.VisitPrecisionAverage
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitTerminalBracketEndpointBudget (bracket_eq upper_shift)
open ColdStartV13.VisitTerminalCalibratedDirect (hi lo rate energy)
open ColdStartV13.VisitTerminalPricedMeasurable (squared contraction)
open ColdStartV13.VisitTerminalCappedBracket (cut)

/-- Original manuscript §6.4 one-noisy-row endpoint inequality. The
curvature term is its actual H^(1/2) z score, and only the square
of the residual gets an a factor. The extra J_s marks may enlarge
the actual two-mark Jcost without changing this proof. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (hμ:μ=densityLaw (vol d (m+1)) f)(L₀:ℕ)(hL₀:1≤L₀){B:ℝ}(hB:0≤B)(cap:fourth μ f≤ENNReal.ofReal ((2:ℝ)^(L₀*B)))(hd:0<dimension (Fin d))(hdl:log (dimension (Fin d))≤L₀)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c)
    (J:Space d→ℝ)(hJ:ContDiff ℝ 4 J)(pJ:C1Poly J)(pDJ:C1Poly (fderiv ℝ J))
    (jPSD:∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    (jInt:Integrable (fun x=>exp (-J x)) volume){K₀:NNReal}(hJK:LipschitzWith K₀ (gradient J))
    {a₀ S₀:ℝ}(na:0≤a₀)(ha₀:a₀≤1)(hS₀:1≤S₀)(hK:∀y,‖hessianRoot J (hJ.of_le (by norm_num)) y‖≤sqrt a₀):
    let X:=Space d
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let _K:=Space (rank d n)
    let A:=(bc m d).trans (physical n hn)
    let g:=fun z=>pairDensity f (A.symm z)*c
    let τ:=μ.prod (stdGaussian X)
    let χ:=(rho η)⁻¹^2
    let y:=fun z:State d (m+1)=>z.1
    let rows₀:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let S₁:=fun z:State d (m+1)=>peek (Fin.last m) z
    let U:=position f J
    let Z₀:=momentum f (ldir η)
    let F₀:=momentum f (act η-ldir η)
    let Hess:=hessianRoot J (hJ.of_le (by norm_num))
    let upper:=ColdStartV13.VisitTerminalTrueCurvaturePrice.upper μ y rows₀ S₁
    τ.map A=densityLaw (((volume:Measure X).prod volume).prod volume) g →
    ContDiff ℝ ω g → TameRatio g 1 →
    ∀ell:ℕ→ℕ,(∀k,∃D≥0,∀z,‖iteratedFDeriv ℝ k g z‖≤D*(1+‖z‖)^(ell k)*g z) →
    let HZ:=VisitTerminalTrueCurvaturePrice.marked y Hess Z₀
    let γ:=stdGaussian X
    let ν:=τ.prod γ
    let S:=side (d:=d) n
    let R:=pair (d:=d) (act η) (ldir η)
    let C:=fun (h p:ℝ)=>
      let O:=fun q:Z m d×X=>(S q.1,VisitTerminalMarkedBayes.center (gain p) h (R q.1)+
        sqrt (var (gain p) χ p h) • q.2)
      (∫q,⟪ν[(fun q:Z m d×X=>U q.1.1)|MeasurableSpace.comap O inferInstance] q,
            ν[(fun q:Z m d×X=>Z₀ q.1.1)|MeasurableSpace.comap O inferInstance] q+(1+h) • ν[(fun q:Z m d×X=>F₀ q.1.1)|MeasurableSpace.comap O inferInstance] q⟫_ℝ ∂ν)
    let expSmall:=(2:ℝ)^(-4*(L₀:ℝ))
    let iStar:=expSmall*S₀
    let Jcost:=average L₀ (fun p=>upper U η p+upper F₀ η p)+iStar
    let Kcost:=average L₀ (upper HZ η)+iStar
    (∀p∈Icc (10:ℝ) (endPoint L₀+4),upper U η p+upper F₀ η p+2*upper HZ η p+
      3*a₀*upper F₀ η p+expSmall≤(2:ℝ)^(20*(L₀:ℝ))*S₀) →
    average L₀ (fun p=>|C (1/p) p-C 0 p|) ≤
      (exp 2+2*((2*(4*price B L₀ (1/8) (1/2))*exp 3)*(exp 2+1)))*
        (Jcost+sqrt (Jcost*Kcost)):=by
  intro X n hn K A g τ χ y rows₀ S₁ U Z₀ F₀ Hess upper hLaw hg ht ell hEll HZ γ ν S R C expSmall iStar Jcost Kcost crude
  have hLR:1≤(L₀:ℝ):=by exact_mod_cast hL₀
  have h4:fourth μ f≠⊤:=(cap.trans_lt ENNReal.ofReal_lt_top).ne
  let P:=bracketMeasure L₀
  let Up:=upper U η
  let Fp:=upper F₀ η
  let Hp:=upper HZ η
  let Gp:=fun p=>Up p+2*Hp p+3*a₀*Fp p
  let Fplus:=fun p=>Fp (p+2)
  let Gplus:=fun p=>Gp (p+2)
  obtain ⟨_,mFp,_,mGp,_,_,_,iFplus,iGplus,nFp,nGp,fs,gs,nJ,nK,nLoss,endcap⟩:=
    VisitTerminalEndpointUpperBudget.actual μ hm f hf hf₀ hμ h4 L₀ hL₀ η J hJ jPSD hJK na ha₀ hS₀ hK crude
  have upper0 (G:State d (m+1)→X)(p:ℝ):0≤upper G η p:=integral_nonneg fun _=>sq_nonneg _
  obtain ⟨phase,_,_,cU,_⟩:=VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ h4 J hJK
  have cF:Continuous F₀:=(phase (act η-ldir η)).1
  let κ:=condDistrib id S τ
  let _:IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S τ))
  let P₀:=τ.map S
  let _:IsProbabilityMeasure P₀:=(Measure.isProbabilityMeasure_map_iff S.continuous.measurable.aemeasurable).2 inferInstance
  let refLaw:=P₀.prod (volume:Measure X)
  let u:=fun j (q:Z m d)=>pos f (std (I:=Fin d) j) (fun y=>fderiv ℝ J y (std j)) q.1
  let z:=fun j (q:Z m d)=>raw f (ldir η) (std (I:=Fin d) j) q.1
  let w:=fun j (q:Z m d)=>raw f (act η-ldir η) (std (I:=Fin d) j) q.1
  have uB(j:Fin d)(q:Z m d):⟪U q.1,std j⟫_ℝ=u j q:=by
    dsimp only [U,u]
    rw [VisitTerminalOriginalPhaseVectors.position_test]
    have eq(y:X):⟪gradient J y,std j⟫_ℝ=fderiv ℝ J y (std j):=toDual_symm_apply
    simp only [eq]
  have zB(j:Fin d)(q:Z m d):⟪Z₀ q.1,std j⟫_ℝ=z j q:=
    VisitTerminalOriginalPhaseVectors.momentum_test f (ldir η) q.1 (std j)
  have wB(j:Fin d)(q:Z m d):⟪F₀ q.1,std j⟫_ℝ=w j q:=
    VisitTerminalOriginalPhaseVectors.momentum_test f (act η-ldir η) q.1 (std j)
  have measBasis (V:State d (m+1)→X)(cV:Continuous V)(j:Fin d):
      Measurable (fun q:Z m d=>⟪V q.1,std j⟫_ℝ):=by
    have c:Continuous (fun q:Z m d=>V q.1):=cV.comp continuous_fst
    have c₀:Continuous (fun _ : Z m d=>std (I:=Fin d) j):=continuous_const
    exact (c.inner c₀).measurable
  have mu(j:Fin d):Measurable (u j):=(funext (uB j)) ▸ measBasis U cU j
  have mz(j:Fin d):Measurable (z j):=(funext (zB j)) ▸ measBasis Z₀ (phase (ldir η)).1 j
  have mw(j:Fin d):Measurable (w j):=(funext (wB j)) ▸ measBasis F₀ cF j
  let dPrice:=fun hp:ℝ×ℝ=>∫q,∑j:Fin d,dens (κ q.1) R (gain hp.2) χ hp.2 hp.1 q.2*
    VisitTerminalPairVariation.price (κ q.1) R (gain hp.2) χ hp.2 hp.1 q.2 (u j) (z j) (w j) ∂refLaw
  let direct:=fun hp:ℝ×ℝ=>∫q,∑j:Fin d,dens (κ q.1) R (gain hp.2) χ hp.2 hp.1 q.2*
    (post (κ q.1) R (gain hp.2) χ hp.2 hp.1 q.2 (u j)*
      post (κ q.1) R (gain hp.2) χ hp.2 hp.1 q.2 (w j)) ∂refLaw
  have mGain:Measurable gain:=by unfold gain;fun_prop
  obtain ⟨md,mdirect,_⟩:=VisitTerminalSignedPrecisionFields.actual P₀ κ R R.continuous.measurable
    gain mGain χ u z w mu mz mw
  apply VisitTerminalSplitBracketFTC.actual L₀ hL₀ (fun p=>C (1/p) p-C 0 p) dPrice direct md mdirect
    Fplus Gplus (mFp.comp (measurable_id.add_const 2)) (mGp.comp (measurable_id.add_const 2))
    (fun p=>nFp (p+2)) (fun p=>nGp (p+2))
    (by unfold price VisitGeneralMixedNormalize.priceCore VisitGeneralSelectedBudget.cap;positivity)
    hS₀ nJ nK
  · intro p hp
    exact VisitTerminalVectorWholeEndpointFTC.actual μ hm f hμ hf hf₀ h4 η i hη J hJK hp.1.le
  · exact iFplus
  · exact iGplus
  · exact fs
  · exact gs
  · exact nLoss
  · intro v hv
    have hSup:v+2∈Icc (10:ℝ) (endPoint L₀+4):=
      ⟨by unfold endPoint at hv;linarith [hv.1,hLR],by linarith [hv.2]⟩
    exact endcap (v+2) hSup
  · intro h hh
    apply VisitTerminalActualCappedDirectBudget.actual μ hm f hf hf₀ h4 L₀ hL₀ η i hη J hJK hh
      (by linarith : 0≤S₀)
    intro p hp
    have hSup:p∈Icc (10:ℝ) (endPoint L₀+4):=⟨hp.1,by linarith [hp.2]⟩
    change Up p+Fp p≤(2:ℝ)^(20*(L₀:ℝ))*S₀
    have H:=crude p hSup
    change Up p+Fp p+2*Hp p+3*a₀*Fp p+expSmall≤(2:ℝ)^(20*(L₀:ℝ))*S₀ at H
    have nε:0≤expSmall:=by dsimp [expSmall];positivity
    nlinarith only [H,upper0 HZ p,mul_nonneg na (upper0 F₀ p),nε]
  · intro h hh j hj a ha v hv hCap
    have jR:(j:ℝ)<100*(L₀:ℝ):=by exact_mod_cast hj
    have a10:10≤a:=by
      change (10:ℝ)≤10+(j:ℝ)
      exact le_add_of_nonneg_right (Nat.cast_nonneg j)
    have vBound:v≤100*(L₀:ℝ)+13:=by dsimp [a] at hv;linarith [hv.2]
    exact VisitTerminalActualLiveMixedWindow.actual μ hm f hf hf₀ hμ hB hLR cap hd hdl η i hη hc
      hh.1 hh.2 a10 hv hCap vBound J hJ pJ pDJ jPSD jInt hJK na hK hLaw hg ht ell hEll
end
end ColdStartV13.VisitTerminalActualNoisyMomentumEndpoint
#print axioms ColdStartV13.VisitTerminalActualNoisyMomentumEndpoint.actual
