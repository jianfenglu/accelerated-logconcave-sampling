import ColdStartV13.VisitTerminalLowerCappedVelocityMatch
import ColdStartV13.VisitTerminalGlobalObservedMark
import ColdStartV13.VisitTerminalOriginalFFrameRead
namespace ColdStartV13.VisitTerminalActualRawVelocityFrame
open Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalKernelContinuity (vel)
open ColdStartV13.VisitTerminalMarkedBayes (center)
open ColdStartV13.VisitTerminalRowLikelihood (var post)
open ColdStartV13.VisitTerminalOriginalMarks (raw)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum momentum_test)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory ProbabilityTheory Gradient
noncomputable section
set_option maxHeartbeats 1230000

/-- On the original raw old tape, the exact physical current equals the
gain times the original frame mark. The marked CE premise is precisely
the already constructed same-frame theorem; no equality to arbitrary
versions of a fixed-side conditional law is assumed. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (h4:fourth μ f≠⊤)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    {h p:ℝ}(hh:0≤h)(hh₁:h≤1/10)(hp:10≤p)(hw:h*(p+2)≤3/2):
    let X:=Space d
    let τ:=μ.prod (stdGaussian X)
    let ν:=τ.prod (stdGaussian X)
    let n:=ncol η i
    let R:=pair (d:=d) (act η) (ldir η)
    let S:=side (d:=d) n
    let κ:=condDistrib id S τ
    let β:=gain p
    let χ:=(rho η)⁻¹^2
    let O:=fun z:Z m d×X=>(S z.1,center β h (R z.1)+Real.sqrt (var β χ p h) • z.2)
    let F:=fun z:Z m d×X=>momentum f (act η-ldir η) z.1.1
    ∀(φ:(X×X)×X→X),Measurable φ →
      ν[F|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (φ ∘ O) →
    ∀q:X,
      (fun z=>post (κ z.1) R β χ p h z.2 (fun a=>⟪q,vel β χ p h (R a) z.2⟫_ℝ))
        =ᵐ[(τ.map S).prod (volume:Measure X)] (fun z=>β*⟪φ z,q⟫_ℝ):=by
  intro X τ ν n R S κ β χ O F φ mφ eφ q
  let r:=act η-ldir η
  let G:=fun a:Z m d=>raw f r q a.1
  let Xq:=innerSL ℝ q
  let P:=fun z:(X×X)×X=>post (κ z.1) R β χ p h z.2 G
  let Q:=fun z:(X×X)×X=>⟪φ z,q⟫_ℝ
  let _:IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S τ))
  obtain ⟨_,_,_,_,_,_,hχ,hχ'⟩:=dirs η i hη
  have hv:0<var β χ p h:=mul_pos (sq_pos_of_pos (VisitTerminalJointFactor.gain_pos (by linarith)))
    (VisitTerminalJointFactor.usable hχ hχ' hh hh₁ hp hw)
  have hM:=((VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ h4 (fun _=>0) (K:=0)
    (by simp [gradient_fun_const,LipschitzWith])).1 r)
  have cG:Continuous G:=by
    have e:G=(fun a:Z m d=>Xq (momentum f r a.1)):=by
      funext a
      exact (momentum_test f r a.1 q).symm.trans (real_inner_comm _ _)
    rw [e]
    exact Xq.continuous.comp (hM.1.comp continuous_fst)
  have iF:Integrable F ν:=(((hM.2.comp_fst (stdGaussian X)).comp_fst (stdGaussian X)).integrable (by norm_num))
  have eG:(Xq:X→ℝ) ∘ F=(fun z:Z m d×X=>G z.1):=by
    funext z
    change ⟪q,momentum f r z.1.1⟫_ℝ=G z.1
    exact (real_inner_comm _ _).trans (momentum_test f r z.1.1 q)
  have iG:Integrable (fun z:Z m d×X=>G z.1) ν:=by
    rw [←eG]
    exact Xq.integrable_comp iF
  have cRaw:=VisitTerminalGlobalObservedMark.actual τ S S.continuous.measurable R R.continuous.measurable hv
    (fun z:X×Z m d=>G z.2) (cG.measurable.comp measurable_snd) iG
  have eRaw:ν[(fun z:Z m d×X=>G z.1)|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (P ∘ O):=cRaw
  have eLin:=Xq.comp_condExp_comm (m:=MeasurableSpace.comap O inferInstance) iF
  rw [eG] at eLin
  have eQ:(Xq:X→ℝ) ∘ φ=Q:=by
    funext z
    change ⟪q,φ z⟫_ℝ=⟪φ z,q⟫_ℝ
    exact real_inner_comm _ _
  have ePQ:(P ∘ O)=ᵐ[ν] (Q ∘ O):=by
    filter_upwards [eRaw,eLin,eφ] with z hz hz' hz''
    change ν[(fun y:Z m d×X=>G y.1)|MeasurableSpace.comap O inferInstance] z=P (O z) at hz
    change Xq (ν[F|MeasurableSpace.comap O inferInstance] z)=
      ν[(fun y:Z m d×X=>G y.1)|MeasurableSpace.comap O inferInstance] z at hz'
    change ν[F|MeasurableSpace.comap O inferInstance] z=φ (O z) at hz''
    exact hz.symm.trans (hz'.symm.trans ((congrArg Xq hz'').trans (congrFun eQ (O z))))
  have mP:Measurable P:=
    (VisitTerminalSideBayes.measurable_post κ R R.continuous.measurable G cG.measurable β χ p).comp
      (show Measurable (fun z:(X×X)×X=>((z.1,h),z.2)) by fun_prop)
  have mQ:Measurable Q:=eQ ▸ Xq.continuous.measurable.comp mφ
  have HP: P=ᵐ[(τ.map S).prod (volume:Measure X)] Q:=
    VisitTerminalCommonNativeRates.remove_noise τ S S.continuous.measurable R R.continuous.measurable hv P Q mP mQ ePQ
  have H:=VisitTerminalLowerCappedVelocityMatch.actual μ hm f hμ hf hf₀ h4 η i hη hh hh₁ hp hw q
  filter_upwards [H,HP] with z hz hpz
  exact hz.trans (congrArg (fun w=>β*w) hpz)
end
end ColdStartV13.VisitTerminalActualRawVelocityFrame
#print axioms ColdStartV13.VisitTerminalActualRawVelocityFrame.actual
