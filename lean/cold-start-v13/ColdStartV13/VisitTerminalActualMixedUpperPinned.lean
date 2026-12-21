import ColdStartV13.VisitTerminalNativeWholeScoreVectorProjection
import ColdStartV13.VisitTerminalNativeUpperReadFields
import ColdStartV13.VisitTerminalOriginalObservedScoreTests
import ColdStartV13.VisitTerminalNFirstAnalyticFrames
import ColdStartV13.VisitTerminalNativeNUpperMoments
import ColdStartV13.VisitTerminalProjectedVectorFourth
namespace ColdStartV13.VisitTerminalActualMixedUpperPinned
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
set_option maxHeartbeats 2300000

/-- The original upper numerical witness is pinned to its full actual lower frame.
Construct the original frame from its exact witnessed signed F, use the
same whole raw observation for position and momentum, and charge only the
single original absolute fourth. The second moments use B_{v+2} on the
original tape, not its unattenuated substitute. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (hμ:μ=densityLaw (vol d (m+1)) f){Q:ℝ}(hQ:0≤Q)(cap:fourth μ f≤ENNReal.ofReal Q)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c)
    {h a v:ℝ}(hh:0≤h)(hh₁:h≤1/10)(ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hvp:h*(v+2)≤3/2)
    (J:Space d→ℝ)(hJ:ContDiff ℝ 4 J)(pJ:C1Poly J)(pDJ:C1Poly (fderiv ℝ J))
    (jPSD:∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    (jInt:Integrable (fun x=>exp (-J x)) volume){K₀:NNReal}(hJK:LipschitzWith K₀ (gradient J))
    {a₀:ℝ}(na:0≤a₀)(hK:∀y,‖hessianRoot J (hJ.of_le (by norm_num)) y‖≤sqrt a₀):
    let X:=Space d
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let K:=Space (rank d n)
    let A:=(bc m d).trans (physical n hn)
    let g:=fun z=>pairDensity f (A.symm z)*c
    let τ:=μ.prod (stdGaussian X)
    let χ:=(rho η)⁻¹^2
    let C:=fixedRead n (act η) (ldir η) hn χ h
    let gain₀:=scaledGain χ h
    let H:=fun q (z:(X×K)×X)=>(z.1.1,gain₀ q • C z.1+sqrt (1-(gain₀ q)^2) • z.2)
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
    ∃(F:(X×X)×K→X)(P:Measure X)(ρ:Kernel X (X×K))(D:X→Frame (Fin d) (Fin d)),
      ContDiff ℝ ∞ F ∧ Relative (fun z=>g z • F z) g ∧
      IsProbabilityMeasure P ∧ IsMarkovKernel ρ ∧
      P=(τ.map ((order:((X×X)×K)→X×(X×K)) ∘ A)).fst ∧
      (τ.map ((order:((X×X)×K)→X×(X×K)) ∘ A))=P ⊗ₘ ρ ∧
      let g₀:=g ∘ (order.symm:X×(X×K)→(X×X)×K)
      let F':=F ∘ (order.symm:X×(X×K)→(X×X)×K)
      let W:=fun N:X=>∫z:X×K,g₀ (N,z) ∂((volume:Measure X).prod (volume:Measure K))
      let pN:=fun N z=>g₀ (N,z)/W N
      let T:=fun q=>(chart C (gain₀ q)).symm
      let mass:=fun N q (z:X×X)=>∫k:K,pairDensity (pN N) (T q (z,k))
      let phi:=fun N q (z:X×X)=>(mass N q z)⁻¹ •
        (∫k:K,pairDensity (pN N) (T q (z,k)) • F' (N,(T q (z,k)).1))
      let L:=fun N q (z:X×X)=>log (mass N q z)+J z.1+‖z.2‖^2/2+
        log (HeatEquation.prefactor X (1-(gain₀ q)^2)/(HeatEquation.prefactor X 1)^2)
      let γ:=stdGaussian X
      let ν:=τ.prod γ
      let O:=fun p (z:Z m d×X)=>(side (d:=d) n z.1,VisitTerminalMarkedBayes.center (gain p) h
        (pair (d:=d) (act η) (ldir η) z.1)+sqrt (var (gain p) χ p h) • z.2)
      let high:=fun p=>(ρ.prod (Kernel.const X γ)).map (H p)
      (∀x,Regular (D x) a v (1/8) (1/2) ∧ (D x).μ=high v x ∧
        (D x).J=J ∧ (D x).gain=VisitTerminalWindowTotalize.gain gain₀ a v ∧
        (D x).N=(fun _=>ContinuousLinearMap.id ℝ X) ∧
        (D x).ψ=phi x v ∧ (D x).φ=phi x ∘ VisitTerminalWindowTotalize.clip a v ∧
        (∀q,(D x).lo v q=L x (VisitTerminalWindowTotalize.clip a v q)) ∧
        Function.uncurry ((D x).upper v)=L x v ∧
        (∀p∈Icc a v,(∀z,0<mass x p z) ∧ ContDiff ℝ 4 (L x p) ∧ ContDiff ℝ ∞ (phi x p))) ∧
      (∀p∈Icc a v,ν.map (fun z=>((O p z).1.2,((O p z).1.1,(O p z).2)))=P ⊗ₘ high p) ∧
      (∀p∈Icc a v,ν[(fun z:Z m d×X=>F₀ z.1.1)|MeasurableSpace.comap (O p) inferInstance]=ᵐ[ν]
        (fun z=>phi (O p z).1.2 p ((O p z).1.1,(O p z).2))) ∧
      let high:=high v
      let u:=fun z:X×(X×X)=>‖(D z.1).pos v z.2‖^2
      let w:=fun z:X×(X×X)=>‖(D z.1).weighted v z.2‖^2
      let f₂:=fun z:X×(X×X)=>‖(D z.1).ψ z.2‖^2
      let a₄:=fun z:X×(X×X)=>‖(D z.1).pos v z.2-gradient (D z.1).J z.2.1‖^4
      Integrable f₂ (P ⊗ₘ high) ∧ Integrable u (P ⊗ₘ high) ∧ Integrable w (P ⊗ₘ high) ∧
      Integrable a₄ (P ⊗ₘ high) ∧ (∫z,a₄ z ∂P ⊗ₘ high)≤Q ∧
      (∫z,f₂ z ∂P ⊗ₘ high)≤upper F₀ η (v+2) ∧
      (∫z,u z+w z ∂P ⊗ₘ high)≤upper U η (v+2)+
        2*upper (ColdStartV13.VisitTerminalTrueCurvaturePrice.marked y Hess Z₀) η (v+2)+3*a₀*upper F₀ η (v+2):=by
  intro X n hn K A g τ χ C gain₀ H y rows₀ S₁ U Z₀ F₀ Hess upper hLaw hg ht ell hEll
  have hfin:fourth μ f≠⊤:=(cap.trans_lt ENNReal.ofReal_lt_top).ne
  have hRel:Relative g g:=by
    intro k
    obtain ⟨D,hD,H⟩:=hEll k
    exact ⟨D,hD,ell k,H⟩
  have gPos(z:(X×X)×K):0<g z:=mul_pos (mul_pos (hf₀ _) (stdDensity_pos _)) hc
  obtain ⟨F,hF,hFR,_,readF⟩:=VisitTerminalOriginalFFrameRead.actual μ hm f hf hf₀ hfin η i hη hc
    hLaw hg ht ell hEll
  obtain ⟨P,ρ,D,prob,mark,eP,eLaw,hFrame,hHigh⟩:=VisitTerminalNFirstAnalyticFrames.actual μ η i hη hh hh₁ ha hv hvp
    g hg ht hRel gPos hLaw F hF hFR J hJ pJ pDJ jPSD jInt
  let _:IsProbabilityMeasure P:=prob
  let _:IsMarkovKernel ρ:=mark
  let high:=(ρ.prod (Kernel.const X (stdGaussian X))).map (H v)
  have mH:Measurable (H v):=by
    change Measurable (fun z:(X×K)×X=>(z.1.1,gain₀ v • C z.1+sqrt (1-(gain₀ v)^2) • z.2))
    exact (measurable_fst.comp measurable_fst).prodMk
      (((C.continuous.measurable.comp measurable_fst).const_smul (gain₀ v)).add
        (measurable_snd.const_smul (sqrt (1-(gain₀ v)^2))))
  let _:IsMarkovKernel high:=Kernel.IsMarkovKernel.map _ mH
  have hv₀:v∈Icc a v:=⟨by linarith [hv.1],le_rfl⟩
  have hv₁:10≤v:=ha.trans hv₀.1
  let E:=((order:((X×X)×K)≃L[ℝ]X×(X×K)).symm)
  let g₀:=g ∘ E
  let F':=F ∘ E
  let W:=fun N:X=>∫z:X×K,g₀ (N,z) ∂((volume:Measure X).prod (volume:Measure K))
  let pN:=fun N z=>g₀ (N,z)/W N
  let T:=fun q=>(chart C (gain₀ q)).symm
  let mass:=fun N q (z:X×X)=>∫k:K,pairDensity (pN N) (T q (z,k))
  let phi:=fun N q (z:X×X)=>(mass N q z)⁻¹ •
    (∫k:K,pairDensity (pN N) (T q (z,k)) • F' (N,(T q (z,k)).1))
  let L:=fun N q (z:X×X)=>log (mass N q z)+J z.1+‖z.2‖^2/2+
    log (HeatEquation.prefactor X (1-(gain₀ q)^2)/(HeatEquation.prefactor X 1)^2)
  have hJd(N:X):(D N).J=J:=(hFrame N).2.2.1
  have hNd(N:X):(D N).N=(fun _=>ContinuousLinearMap.id ℝ X):=(hFrame N).2.2.2.2.1
  have hφ(N:X):(D N).ψ=phi N v:=(hFrame N).2.2.2.2.2.1
  have hLv(N:X):Function.uncurry ((D N).upper v)=L N v:=(hFrame N).2.2.2.2.2.2.2.2.1
  have hAnal(N:X):(∀z,0<mass N v z) ∧ ContDiff ℝ 4 (L N v) :=
    ⟨((hFrame N).2.2.2.2.2.2.2.2.2 v hv₀).1,((hFrame N).2.2.2.2.2.2.2.2.2 v hv₀).2.1⟩
  let γ:=stdGaussian X
  let ν:=(μ.prod γ).prod γ
  let O:=fun z:Z m d×X=>(side (d:=d) n z.1,VisitTerminalMarkedBayes.center (gain v) h
    (pair (d:=d) (act η) (ldir η) z.1)+sqrt (var (gain v) χ v h) • z.2)
  have eO:O=VisitTerminalCalibratedDirect.lo y rows₀ S₁ η i h v:=funext (VisitTerminalOriginalReadSameLo.actual η i h v)
  have my:Measurable y:=measurable_fst
  have mr:Measurable rows₀:=by
    apply Measurable.of_eval
    intro j
    exact (peek j.castSucc).continuous.measurable
  have ms:Measurable S₁:=(peek (Fin.last m)).continuous.measurable
  have mO:Measurable O:=by
    rw [eO]
    exact (VisitTerminalCalibratedDirect.measurable_lo y my rows₀ mr S₁ ms η i h).comp
      ((measurable_const (a:=v)).prodMk measurable_id)
  let Qread:=fun z:Z m d×X=>((O z).1.2,((O z).1.1,(O z).2))
  have hQread:ν.map Qread=P ⊗ₘ high:=hHigh v hv₀
  obtain ⟨mφ,mU,mW,mZ⟩:=VisitTerminalOriginalMeasuredHighFields.actual g₀
    (hg.continuous.measurable.comp E.continuous.measurable) F'
    (hF.continuous.measurable.comp E.continuous.measurable) C (gain₀ v) J hJ jPSD
    (fun N=>(hAnal N).2) D v hJd hNd hφ hLv
  have scalarTest:=VisitTerminalOriginalScorePosteriorRead.actual μ f hf hf₀ η i hη hc J
    (hJ.of_le (by norm_num)) hh hh₁ hv₁ hvp hLaw hg ht hRel (fun N=>(hAnal N).1)
    (fun N=>(hAnal N).2.differentiable (by norm_num))
  obtain ⟨eU,eW,eAbs⟩:=VisitTerminalScoreTestsToVectorCE.actual μ hm f hf hf₀ hfin hμ η i hη J
    (hJ.of_le (by norm_num)) hJK hh hh₁ hv₁ hvp (fun N=>L N v)
    (fun q=>scalarTest.mono (fun yn hz o=>hz q o))
  have eFce:=readF hh hh₁ hv₁ hvp
  have hFce:(fun z=>(D (Qread z).1).ψ (Qread z).2)=ᵐ[ν]
      ν[(fun z:Z m d×X=>F₀ z.1.1)|MeasurableSpace.comap O inferInstance]:=by
    have hPhi:(fun z=>(D (Qread z).1).ψ (Qread z).2)=ᵐ[ν]
        (fun z=>phi (Qread z).1 v (Qread z).2):=
      ae_of_all _ (fun z=>congrFun (hφ (Qread z).1) (Qread z).2)
    exact hPhi.trans eFce.symm
  have uId(N:X)(z:X×X):(D N).pos v z=posScore (L N v) z:=by
    have H:=VisitTerminalIdentityFrameCosts.actual (D N) (hNd N) v z
      ((hLv N).symm ▸ (hAnal N).2.differentiable (by norm_num) z)
    exact H.1.trans (congrArg (fun L=>posScore L z) (hLv N))
  have wId(N:X)(z:X×X):(D N).weighted v z=Hess z.1 (momScore (L N v) z):=by
    have H:=VisitTerminalIdentityFrameCosts.actual (D N) (hNd N) v z
      ((hLv N).symm ▸ (hAnal N).2.differentiable (by norm_num) z)
    rw [H.2,hLv N]
    simp only [Hess,hJd N]
  obtain ⟨im,_,_,cU,iU⟩:=VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ hfin J hJK
  have iZ:MemLp Z₀ 2 μ:=((im (ldir η)).2).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)
  have iF:MemLp F₀ 2 μ:=((im (act η-ldir η)).2).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)
  have iU₂:MemLp U 2 μ:=iU.mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)
  have mK:StronglyMeasurable Hess:=(hessianRoot_continuous J (hJ.of_le (by norm_num)) jPSD).stronglyMeasurable
  let ZF:=fun x=>Z₀ x+(1+h) • F₀ x
  have iZF:MemLp ZF 2 μ:=iZ.add (iF.const_smul (1+h))
  have mZF:Measurable ZF:=((im (ldir η)).1.add ((im (act η-ldir η)).1.const_smul (1+h))).measurable
  have iK:=VisitTerminalThreeMarkBudget.weighted_mem μ y my Hess mK _ hK ZF mZF iZF
  have ewκ:=VisitTerminalNativeBasisProjection.weighted ν O (fun z:Z m d×X=>ZF z.1.1)
    (fun z:(X×X)×X=>Hess z.1.1) (mK.comp_measurable (measurable_fst.comp measurable_fst))
    (((iZF.comp_fst γ).comp_fst γ).integrable (by norm_num))
    (((iK.comp_fst γ).comp_fst γ).integrable (by norm_num))
    (fun z:(X×X)×X=>momScore (L z.1.2 v) (z.1.1,z.2)) (gain v) eW
  have eUa:(fun z=>(D (Qread z).1).pos v (Qread z).2)=ᵐ[ν]
      (fun z=>posScore (L (Qread z).1 v) (Qread z).2):=
    ae_of_all ν (fun z=>uId (Qread z).1 (Qread z).2)
  have eWa:(fun z=>(D (Qread z).1).weighted v (Qread z).2)=ᵐ[ν]
      (fun z=>Hess (Qread z).2.1 (momScore (L (Qread z).1 v) (Qread z).2)):=
    ae_of_all ν (fun z=>wId (Qread z).1 (Qread z).2)
  have eAa:(fun z=>(D (Qread z).1).pos v (Qread z).2-gradient (D (Qread z).1).J (Qread z).2.1)=ᵐ[ν]
      (fun z=>posScore (L (Qread z).1 v) (Qread z).2-gradient J (Qread z).2.1):=
    ae_of_all ν (fun z=>by dsimp only;rw [uId,hJd])
  have eU':(fun z=>(D (Qread z).1).pos v (Qread z).2)=ᵐ[ν]
      ν[(fun z:Z m d×X=>U z.1.1)|MeasurableSpace.comap O inferInstance]:=eUa.trans eU
  have eW':(fun z=>(D (Qread z).1).weighted v (Qread z).2)=ᵐ[ν]
      (fun z=>gain v • ν[(fun q:Z m d×X=>Hess (y q.1.1) (ZF q.1.1))|MeasurableSpace.comap O inferInstance] z):=
    eWa.trans ewκ
  have eA':(fun z=>(D (Qread z).1).pos v (Qread z).2-
        gradient (D (Qread z).1).J (Qread z).2.1)=ᵐ[ν]
      ν[(fun z:Z m d×X=>absolute f z.1.1)|MeasurableSpace.comap O inferInstance]:=eAa.trans eAbs
  have hA₄:=VisitTerminalProjectedVectorFourth.actual μ f hf hf₀ hQ cap O mO
  have r:=VisitTerminalNativeNUpperMoments.actual μ y my rows₀ mr S₁ U Z₀ F₀ (absolute f)
    ms cU.measurable (im (ldir η)).1.measurable (im (act η-ldir η)).1.measurable iU₂ iZ iF
    Hess mK na hK η i hη (C:=Q) hh hh₁ hv₁ hvp P high D
  dsimp only at r
  rw [←eO] at r
  refine ⟨F,P,ρ,D,hF,hFR,prob,mark,eP,eLaw,hFrame,hHigh,?_,
    r hQread mφ mU mW mZ hFce eU' eW' eA' hA₄.1 hA₄.2⟩
  intro p hp
  have hP:10≤p:=ha.trans hp.1
  have hCap:h*(p+2)≤3/2:=(mul_le_mul_of_nonneg_left (by linarith [hp.2]) hh).trans hvp
  exact readF hh hh₁ hP hCap
end
end ColdStartV13.VisitTerminalActualMixedUpperPinned
#print axioms ColdStartV13.VisitTerminalActualMixedUpperPinned.actual
