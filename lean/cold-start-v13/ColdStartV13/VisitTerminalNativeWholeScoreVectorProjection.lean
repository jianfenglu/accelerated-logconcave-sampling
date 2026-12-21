import ColdStartV13.VisitTerminalWeightedRows
import ColdStartV13.VisitTerminalLiteralMixedTrace
import ColdStartV13.VisitTerminalOriginalPhaseVectors
import ColdStartV13.VisitTerminalGlobalObservedDensity
import ColdStartV13.VisitTerminalLowerCappedScalarMatch
namespace ColdStartV13.VisitTerminalNativeBasisProjection
open MeasureTheory Filter ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open scoped ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 760000
variable {A Q I:Type*}[MeasurableSpace A][MeasurableSpace Q][Fintype I]
local notation "X" => V I

/-- Coordinate testing determines the actual vector conditional field.
All coordinates are tested on the same original observation, and only a
finite basis intersection is taken. -/
theorem vectors (μ:Measure A)[IsFiniteMeasure μ](O:A→Q)(Z:A→X)(iZ:Integrable Z μ)
    (F:Q→X)(b:ℝ):
    let M:=MeasurableSpace.comap O inferInstance
    (∀i:I,(fun z=>⟪F (O z),std i⟫_ℝ)=ᵐ[μ]
      (fun z=>b*μ[(fun a=>⟪Z a,std i⟫_ℝ)|M] z)) →
    (fun z=>F (O z))=ᵐ[μ] (fun z=>b • μ[Z|M] z):=by
  intro M h
  have e(i:I):(fun z=>⟪F (O z),std i⟫_ℝ)=ᵐ[μ]
      (fun z=>⟪b • μ[Z|M] z,std i⟫_ℝ):=by
    let L:=innerSL ℝ (std (I:=I) i)
    have H:=L.comp_condExp_comm (m:=M) iZ
    have hL:(fun z=>⟪μ[Z|M] z,std i⟫_ℝ)=ᵐ[μ] μ[(fun z=>⟪Z z,std i⟫_ℝ)|M]:=by
      have eZ:((L:X→ℝ) ∘ Z)=(fun z=>⟪Z z,std i⟫_ℝ):=by
        funext z
        change ⟪std i,Z z⟫_ℝ=_
        exact real_inner_comm _ _
      have eCE:((L:X→ℝ) ∘ μ[Z|M])=(fun z=>⟪μ[Z|M] z,std i⟫_ℝ):=by
        funext z
        change ⟪std i,μ[Z|M] z⟫_ℝ=_
        exact real_inner_comm _ _
      rwa [eZ,eCE] at H
    apply (h i).trans
    filter_upwards [hL] with z hz
    change b*μ[(fun z=>⟪Z z,std i⟫_ℝ)|M] z=⟪b • μ[Z|M] z,std i⟫_ℝ
    rw [real_inner_smul_left,hz]
  filter_upwards [ae_all_iff.mpr e] with z hz
  ext i
  have h:=hz i
  simpa only [std,EuclideanSpace.inner_basisFun_real] using h

/-- Root-Hessian weight is retained in the original observed position,
so it commutes with the true actual conditional mark even before taking
its norm. The native gain multiplier is unchanged. -/
theorem weighted (μ:Measure A)[IsFiniteMeasure μ](O:A→Q)(Z:A→X)
    (K:Q→X→L[ℝ]X)(mK:StronglyMeasurable K)(iZ:Integrable Z μ)
    (iK:Integrable (fun z=>K (O z) (Z z)) μ)(F:Q→X)(b:ℝ)
    (e:(fun z=>F (O z))=ᵐ[μ] (fun z=>b • μ[Z|MeasurableSpace.comap O inferInstance] z)):
    (fun z=>K (O z) (F (O z)))=ᵐ[μ]
      (fun z=>b • μ[(fun a=>K (O a) (Z a))|MeasurableSpace.comap O inferInstance] z):=by
  let M:=MeasurableSpace.comap O inferInstance
  have H:StronglyMeasurable[M] (K ∘ O):=
    mK.comp_measurable (Measurable.of_comap_le le_rfl)
  have hK:=condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.id ℝ (X→L[ℝ]X)) H iK iZ
  filter_upwards [e,hK] with z hz hk
  change K (O z) (F (O z))=b • μ[(fun a=>K (O a) (Z a))|M] z
  rw [hz,map_smul]
  exact congrArg (fun a:X=>b • a) hk.symm
end
end ColdStartV13.VisitTerminalNativeBasisProjection
#print axioms ColdStartV13.VisitTerminalNativeBasisProjection.vectors
#print axioms ColdStartV13.VisitTerminalNativeBasisProjection.weighted
namespace ColdStartV13.VisitTerminalScoreTestsToVectorCE
open Set Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalOriginalMarks (pos raw)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (position momentum absolute)
open ColdStartV13.VisitTerminalRowLikelihood (var post)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalActualScalarTransport (normal)
open ColdStartV13.VisitTerminalPaidField (lin)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped RealInnerProductSpace ContDiff ProbabilityTheory MeasureTheory ENNReal Gradient
noncomputable section
set_option maxHeartbeats 1550000

/-- Lift the exact scalar same-original-fibre tests to the original whole
physical vector conditional fields. Only finitely many simultaneous
coordinates are used; the numerical fourth is bounded jointly, not at N. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)(h4:fourth μ f≠⊤)
    (hμ:μ=densityLaw (vol d (m+1)) f)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    (J:Space d→ℝ)(_hJ:ContDiff ℝ 2 J){K:NNReal}(hJK:LipschitzWith K (gradient J))
    {h p:ℝ}(hh:0≤h)(hh₁:h≤1/10)(hp:10≤p)(hw:h*(p+2)≤3/2)
    (L:Space d→(Space d×Space d)→ℝ):
    let X:=Space d
    let γ:=stdGaussian X
    let τ:=μ.prod γ
    let ν:=τ.prod γ
    let n:=ncol η i
    let e:=act η
    let l:=ldir η
    let R:=pair (d:=d) e l
    let S:=side (d:=d) n
    let κ:=condDistrib id S τ
    let χ:=(rho η)⁻¹^2
    let b:=gain p
    let H:=fun z:Z m d×X=>(S z.1,VisitTerminalMarkedBayes.center b h (R z.1)+sqrt (var b χ p h) • z.2)
    let M:=MeasurableSpace.comap H inferInstance
    let u:=fun x:(X×X)×X=>posScore (L x.1.2) (x.1.1,x.2)
    let w:=fun x:(X×X)×X=>momScore (L x.1.2) (x.1.1,x.2)
    let U:=fun z:Z m d×X=>position f J z.1.1
    let Z₀:=fun z:Z m d×X=>momentum f l z.1.1+(1+h) • momentum f (e-l) z.1.1
    let A₀:=fun z:Z m d×X=>absolute f z.1.1
    (∀q,∀ᵐ yn∂τ.map S,∀o,
      post (κ yn) R b χ p h o (fun z=>pos f q (fun y=>fderiv ℝ J y q) z.1)=⟪posScore (L yn.2) (yn.1,o),q⟫_ℝ ∧
      ⟪q,o⟫_ℝ+normal (κ yn) R b χ p h q o=⟪momScore (L yn.2) (yn.1,o),q⟫_ℝ) →
    (fun z=>u (H z))=ᵐ[ν] ν[U|M] ∧
      (fun z=>w (H z))=ᵐ[ν] (fun z=>b • ν[Z₀|M] z) ∧
      (fun z=>u (H z)-gradient J (H z).1.1)=ᵐ[ν] ν[A₀|M]:=by
  intro X γ τ ν n e l R S κ χ b H M u w U Z₀ A₀ hTest
  dsimp only [M]
  clear M
  let _:IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S τ))
  obtain ⟨_,_,_,_,_,_,hχ,hχ'⟩:=dirs η i hη
  have hv:0<var b χ p h:=mul_pos (sq_pos_of_pos (VisitTerminalJointFactor.gain_pos (by linarith)))
    (VisitTerminalJointFactor.usable hχ hχ' hh hh₁ hp hw)
  obtain ⟨z4,cA,iA,cU,iU⟩:=VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ h4 J hJK
  have mR:Measurable (fun z:Z m d×X=>R z.1):=R.continuous.measurable.comp measurable_fst
  have mO:Measurable (fun z:Z m d×X=>VisitTerminalMarkedBayes.center b h (R z.1)+sqrt (var b χ p h) • z.2):=by
    unfold VisitTerminalMarkedBayes.center
    have mb:Measurable (fun _ : Z m d×X=>b):=measurable_const
    have mh:Measurable (fun _ : Z m d×X=>h):=measurable_const
    have mv:Measurable (fun _ : Z m d×X=>sqrt (var b χ p h)):=measurable_const
    exact (mb.smul (mR.fst.add (mh.smul mR.snd))).add (mv.smul measurable_snd)
  have mH:Measurable H:=(S.continuous.measurable.comp measurable_fst).prodMk mO
  obtain ⟨_,hLaw⟩:=VisitTerminalGlobalObservedDensity.actual τ S S.continuous.measurable R R.continuous.measurable hv
  let O:=fun x:(X×X)×X=>VisitTerminalPairedRow.dens (κ x.1) R b χ p h x.2
  have liftSide (G:(X×X)×X→Prop)(hG:∀ᵐ yy∂τ.map S,∀o,G (yy,o)):
      ∀ᵐ z∂ν,G (H z):=by
    have P:∀ᵐ y∂(τ.map S).prod (volume:Measure X),G y:=by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=τ.map S) (ν:=(volume:Measure X))).ae hG] with z hz
      exact hz z.2
    have PW:∀ᵐ y∂((τ.map S).prod (volume:Measure X)).withDensity (ENNReal.ofReal ∘ O),G y:=
      (Measure.ae_le_iff_absolutelyContinuous.2 (withDensity_absolutelyContinuous _ _)) P
    have Q:∀ᵐ y∂ν.map H,G y:=hLaw.symm ▸ PW
    exact ae_of_ae_map mH.aemeasurable Q
  have liftProd (G:(X×X)×X→Prop)(hG:∀ᵐ y∂(τ.map S).prod (volume:Measure X),G y):
      ∀ᵐ z∂ν,G (H z):=by
    have PW:∀ᵐ y∂((τ.map S).prod (volume:Measure X)).withDensity (ENNReal.ofReal ∘ O),G y:=
      (Measure.ae_le_iff_absolutelyContinuous.2 (withDensity_absolutelyContinuous _ _)) hG
    have Q:∀ᵐ y∂ν.map H,G y:=hLaw.symm ▸ PW
    exact ae_of_ae_map mH.aemeasurable Q
  have gradTest (z:State d (m+1))(q:X):⟪position f J z,q⟫_ℝ=pos f q (fun y=>fderiv ℝ J y q) z:=by
    rw [VisitTerminalOriginalPhaseVectors.position_test]
    have eJ(y:X):⟪gradient J y,q⟫_ℝ=fderiv ℝ J y q:=toDual_symm_apply
    simp only [eJ]
  have IU:Integrable U ν:=(((iU.integrable (by norm_num)).comp_fst γ).comp_fst γ)
  have IZ:Integrable Z₀ ν:=(((((z4 l).2).add (((z4 (e-l)).2).const_smul (1+h))).integrable (by norm_num)).comp_fst γ).comp_fst γ
  have eu:(fun z=>u (H z))=ᵐ[ν] ν[U|MeasurableSpace.comap H inferInstance]:=by
    have e₁:=VisitTerminalNativeBasisProjection.vectors ν H U IU u 1
    apply (e₁ ?_).trans (ae_of_all _ (fun z=>one_smul ℝ _))
    intro j
    let q:=std (I:=Fin d) j
    let F:=fun z:Z m d=>⟪position f J z.1,q⟫_ℝ
    have mF:Measurable F:=((cU.comp continuous_fst).inner continuous_const).measurable
    have iF:Integrable F τ:=(((iU.continuousLinearMap_comp (innerSL ℝ q)).integrable
      (by norm_num)).comp_fst γ).congr (ae_of_all _ (fun z=>by
        change ⟪q,position f J z.1⟫_ℝ=⟪position f J z.1,q⟫_ℝ
        exact real_inner_comm _ _))
    have old:=VisitTerminalTrueSidePosterior.original τ S S.continuous.measurable R R.continuous.measurable F mF iF hv
    have s₀:=liftSide
      (fun x=>post (κ x.1) R b χ p h x.2 (fun z=>pos f q (fun y=>fderiv ℝ J y q) z.1)=⟪u x,q⟫_ℝ)
      (hTest q |>.mono (fun y hy o=>(hy o).1))
    filter_upwards [old,s₀] with z a b₀
    have FE:(F ∘ Prod.fst)=fun x=>⟪U x,q⟫_ℝ:=rfl
    change (ν[F ∘ Prod.fst|MeasurableSpace.comap H inferInstance]) z=
      post (κ (H z).1) R b χ p h (H z).2 F at a
    rw [one_mul,←FE,a]
    simpa only [F,gradTest] using b₀.symm
  have ew:(fun z=>w (H z))=ᵐ[ν] (fun z=>b • ν[Z₀|MeasurableSpace.comap H inferInstance] z):=by
    apply VisitTerminalNativeBasisProjection.vectors ν H Z₀ IZ w b
    intro j
    let q:=std (I:=Fin d) j
    let F₁:=fun z:Z m d=>raw f l q z.1
    let F₂:=fun z:Z m d=>raw f (e-l) q z.1
    let F:=fun z:Z m d=>F₁ z+(1+h)*F₂ z
    have mF₁:Measurable F₁:=((VisitTerminalNativeProjected.raw_cont f hf hf₀ l q).comp continuous_fst).measurable
    have mF₂:Measurable F₂:=((VisitTerminalNativeProjected.raw_cont f hf hf₀ (e-l) q).comp continuous_fst).measurable
    have iF₁:Integrable F₁ τ:=((VisitTerminalRowMarkMoments.rawFour μ hm f hf hf₀ h4 l q).integrable (by norm_num)).comp_fst γ
    have iF₂:Integrable F₂ τ:=((VisitTerminalRowMarkMoments.rawFour μ hm f hf hf₀ h4 (e-l) q).integrable (by norm_num)).comp_fst γ
    have old:=VisitTerminalTrueSidePosterior.original τ S S.continuous.measurable R R.continuous.measurable
      F (mF₁.add (mF₂.const_mul _)) (iF₁.add (iF₂.const_mul _)) hv
    have hNorm:=liftSide
      (fun x=>⟪q,x.2⟫_ℝ+normal (κ x.1) R b χ p h q x.2=⟪w x,q⟫_ℝ)
      (hTest q |>.mono (fun y hy o=>(hy o).2))
    have hmP:=liftProd _ (VisitTerminalLowerCappedScalarMatch.actual μ hm f hμ hf hf₀ h4 η i hη hh hh₁ hp hw q)
    have h1:=liftSide (fun x=>Integrable F₁ (κ x.1))
      ((VisitTerminalRowMarkMoments.fibres τ S S.continuous.measurable F₁ mF₁ iF₁).mono (fun _ hy _=>hy))
    have h2:=liftSide (fun x=>Integrable F₂ (κ x.1))
      ((VisitTerminalRowMarkMoments.fibres τ S S.continuous.measurable F₂ mF₂ iF₂).mono (fun _ hy _=>hy))
    have FE:(F ∘ Prod.fst)=fun x=>⟪Z₀ x,q⟫_ℝ:=by
      funext x
      simp only [Function.comp_apply,F,F₁,F₂,Z₀,inner_add_left,real_inner_smul_left,
        VisitTerminalOriginalPhaseVectors.momentum_test]
    filter_upwards [old,hNorm,hmP,h1,h2] with z oz hz hz' h1' h2'
    change ⟪w (H z),q⟫_ℝ=b*ν[(fun x=>⟪Z₀ x,q⟫_ℝ)|MeasurableSpace.comap H inferInstance] z
    change (ν[F ∘ Prod.fst|MeasurableSpace.comap H inferInstance]) z=
      post (κ (H z).1) R b χ p h (H z).2 F at oz
    change b*(post (κ (H z).1) R b χ p h (H z).2 F₁+(1+h)*post (κ (H z).1) R b χ p h (H z).2 F₂)=
      ⟪q,(H z).2⟫_ℝ+normal (κ (H z).1) R b χ p h q (H z).2 at hz'
    rw [←FE,oz,←hz,←hz']
    congr 1
    symm
    simpa only [F,one_mul] using lin (κ (H z).1) R R.continuous.measurable hv (H z).2
      F₁ F₂ mF₁ mF₂ h1' h2' 1 (1+h)
  refine ⟨eu,ew,?_⟩
  let B:=fun z:Z m d×X=>gradient J (H z).1.1
  have eB:(fun z=>U z-A₀ z)=B:=by
    funext z
    change (absolute f z.1.1+gradient J z.1.1.1)-absolute f z.1.1=gradient J z.1.1.1
    abel
  have IA:Integrable A₀ ν:=(((iA.integrable (by norm_num)).comp_fst γ).comp_fst γ)
  have IB:Integrable B ν:=eB ▸ IU.sub IA
  have mB:StronglyMeasurable[MeasurableSpace.comap H inferInstance] B:=
    (hJK.continuous.comp (continuous_fst.comp continuous_fst)).stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl)
  have cB:ν[B|MeasurableSpace.comap H inferInstance]=ᵐ[ν] B:=(condExp_of_stronglyMeasurable (μ:=ν) mH.comap_le mB IB).eventuallyEq
  have Hsub:ν[B|MeasurableSpace.comap H inferInstance]=ᵐ[ν] (fun z=>ν[U|MeasurableSpace.comap H inferInstance] z-ν[A₀|MeasurableSpace.comap H inferInstance] z):=eB ▸ condExp_sub IU IA _
  filter_upwards [eu,cB,Hsub] with z zu zB zH
  rw [zu]
  change ν[U|MeasurableSpace.comap H inferInstance] z-B z=_
  rw [←zB,zH]
  abel
end
end ColdStartV13.VisitTerminalScoreTestsToVectorCE
#print axioms ColdStartV13.VisitTerminalScoreTestsToVectorCE.actual
