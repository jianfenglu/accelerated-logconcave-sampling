import ColdStartV13.VisitTerminalIntegratedPhysicalBracket
namespace ColdStartV13.VisitTerminalCommonNativeRates
open Real MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology
open ColdStartV13.HeatEquation (prefactor)
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open ColdStartV13.VisitTerminalPairedRow ColdStartV13.VisitTerminalPairVariation
open ColdStartV13.VisitTerminalNativeConservativeMass ColdStartV13.VisitTerminalActualScalarTransport
noncomputable section
set_option maxHeartbeats 800000
/-- Take only a countable intersection of true conditional-score versions in h.
No continuity in the latent or retained condition is used. Consequently the
already integrable exact signed derivative can be replaced on the original
Fubini measure by its conservative derivative without a second domination. -/
theorem rates {A:Type*}[MeasurableSpace A](μ:Measure A){l u:ℝ}(hlu:l<u)
    (f g D K:ℝ→A→ℝ)
    (he:∀t∈Ioo l u,f t=ᵐ[μ] g t)
    (hd:∀ᵐa∂μ,∀t∈Ioo l u,HasDerivAt (fun v=>f v a) (D t a) t ∧ HasDerivAt (fun v=>g v a) (K t a) t):
    ∀ᵐa∂μ,∀t∈Ioo l u,D t a=K t a:=by
  let J:=Ioo l u
  let :Nonempty J:=⟨⟨(u+l)/2,by dsimp [J];constructor <;> linarith⟩⟩
  let X:=denseSeq J
  have hx:∀ᵐa∂μ,∀n:ℕ,f (X n) a=g (X n) a:=ae_all_iff.2 (fun n=>he _ (X n).2)
  filter_upwards [hx,hd] with a ha hd'
  let F:=fun t:J=>f t a
  let G:=fun t:J=>g t a
  have hf:Continuous F:=continuous_iff_continuousAt.2 (fun t=>(hd' t t.2).1.continuousAt.comp continuous_subtype_val.continuousAt)
  have hg:Continuous G:=continuous_iff_continuousAt.2 (fun t=>(hd' t t.2).2.continuousAt.comp continuous_subtype_val.continuousAt)
  have hFG:F=G:=(denseRange_denseSeq J).equalizer hf hg (funext ha)
  intro t ht
  have near:(fun t'=>f t' a)=ᶠ[𝓝 t] (fun t'=>g t' a):=(show ∀ᶠ a in 𝓝 t,a∈Ioo l u from Ioo_mem_nhds ht.1 ht.2).mono (fun y hy=>congrFun hFG ⟨y,hy⟩)
  exact (hd' t ht).1.unique ((hd' t ht).2.congr_of_eventuallyEq near)

/-- The positive actual Gaussian row gives Lebesgue equivalence on each fixed
side. This removes the h-dependent observation measure BEFORE selecting h's. -/
theorem positive_read {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
    {A:Type*}[MeasurableSpace A](μ:Measure A)[IsProbabilityMeasure μ](R:A→E×E)(mR:Measurable R){b χ p h:ℝ}(hv:0<var b χ p h):
    (volume:Measure E) ≪ (μ.prod (stdGaussian E)).map (fun z=>VisitTerminalMarkedBayes.center b h (R z.1)+Real.sqrt (var b χ p h) • z.2):=by
  rw [marginal R mR hv]
  apply withDensity_absolutelyContinuous'
  · have H:=VisitTerminalAllOutputJets.marked μ R mR hv (fun _=>1) measurable_const (integrable_const _) 1
    exact ((H.continuous.const_mul _).measurable.ennreal_ofReal).aemeasurable
  · apply ae_of_all;intro o
    exact (ENNReal.ofReal_pos.mpr (mul_pos (by unfold prefactor;positivity) (denom R mR hv o))).ne'
end
end ColdStartV13.VisitTerminalCommonNativeRates
#print axioms ColdStartV13.VisitTerminalCommonNativeRates.rates
#print axioms ColdStartV13.VisitTerminalCommonNativeRates.positive_read
namespace ColdStartV13.VisitTerminalCommonNativeRates
open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory MeasureTheory
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
noncomputable section
set_option maxHeartbeats 800000
variable {A E Θ:Type*}[MeasurableSpace A][Nonempty A][StandardBorelSpace A][MeasurableSpace Θ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
/-- From a true equality on the original tape to the fixed (side × volume)
reference, preserving null sets. It DOES NOT impose equality at every side. -/
theorem remove_noise (μ:Measure A)[IsProbabilityMeasure μ](S:A→Θ)(mS:Measurable S)(R:A→E×E)(mR:Measurable R)
    {b χ p h:ℝ}(hv:0<var b χ p h)(F G:Θ×E→ℝ)(mF:Measurable F)(mG:Measurable G):
    let O:=fun z:A×E=>VisitTerminalMarkedBayes.center b h (R z.1)+Real.sqrt (var b χ p h) • z.2
    (fun z=>F (S z.1,O z))=ᵐ[μ.prod (stdGaussian E)] (fun z=>G (S z.1,O z)) →
    F=ᵐ[(μ.map S).prod (volume:Measure E)] G:=by
  intro O he
  let γ:=stdGaussian E
  let κ:=condDistrib id S μ
  let f:=fun z:A×E=>(S z.1,z)
  let T:=fun z:Θ×(A×E)=>(z.1,O z.2)
  let k:=κ ×ₖ Kernel.const Θ γ
  let m:=μ.map S
  let :IsProbabilityMeasure m:=(Measure.isProbabilityMeasure_map_iff mS.aemeasurable).2 inferInstance
  have hp:=VisitTerminalTrueSidePosterior.split μ S mS γ
  have mo:Measurable O:=by
    have hRE:Measurable (fun z:A×E=>R z.1):=mR.comp measurable_fst
    dsimp only [O,VisitTerminalMarkedBayes.center]
    exact (measurable_const.smul ((measurable_fst.comp hRE).add (measurable_const.smul (measurable_snd.comp hRE)))).add (measurable_const.smul measurable_snd)
  have mt:Measurable T:=measurable_fst.prodMk (mo.comp measurable_snd)
  have H:∀ᵐz∂m ⊗ₘ k,F (T z)=G (T z):=by
    rw [←hp.map_eq]
    exact (ae_map_iff hp.measurable.aemeasurable (measurableSet_eq_fun (mF.comp mt) (mG.comp mt))).2 he
  have hk:=Measure.ae_ae_of_ae_compProd H
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun mF mG)).2
  filter_upwards [hk] with θ h₀
  have e₀:k θ=(κ θ).prod γ:=by simp only [k,Kernel.prod_apply,Kernel.const_apply]
  rw [e₀] at h₀
  let :IsProbabilityMeasure (κ θ):=inferInstanceAs (IsProbabilityMeasure (condDistrib id S μ θ))
  have h₁:∀ᵐo∂((κ θ).prod γ).map O,F (θ,o)=G (θ,o):=
    (ae_map_iff mo.aemeasurable (measurableSet_eq_fun (mF.comp measurable_prodMk_left) (mG.comp measurable_prodMk_left))).2 h₀
  exact (positive_read (κ θ) R mR hv).ae_le h₁
end
end ColdStartV13.VisitTerminalCommonNativeRates
#print axioms ColdStartV13.VisitTerminalCommonNativeRates.remove_noise
namespace ColdStartV13.VisitTerminalAffineReadVersion
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open ColdStartV13.VisitTerminalTrueSidePosterior ColdStartV13.VisitTerminalPaidField ColdStartV13.VisitTerminalPaidPhysical
open ColdStartV13.VisitTerminalKernelContinuity ColdStartV13.VisitTerminalActualScalarTransport
open scoped ProbabilityTheory MeasureTheory
noncomputable section
variable {A E Θ:Type*}[MeasurableSpace A][StandardBorelSpace A][Nonempty A][MeasurableSpace Θ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
set_option maxHeartbeats 800000
/-- Affine observation-dependent Gaussian marks retain their own current O, unlike a
new independent likelihood draw. This normal form binds both physical score and
unmarked velocity to the same conditional version. -/
theorem old_add_read (μ:Measure A)[IsProbabilityMeasure μ](S:A→Θ)(mS:Measurable S)
    (R:A→E×E)(mR:Measurable R){b χ p h:ℝ}(hv:0<var b χ p h)
    (F:A→ℝ)(mF:Measurable F)(iF:Integrable F μ)(T:E→ℝ)(mT:Measurable T):
    let O:=fun z:A×E=>VisitTerminalMarkedBayes.center b h (R z.1)+Real.sqrt (var b χ p h) • z.2
    let Q:=fun z:A×E=>(S z.1,O z)
    let ν:=μ.prod (stdGaussian E)
    let κ:=condDistrib id S μ
    Integrable (T ∘ O) ν →
    ν[fun z=>F z.1+T (O z)|MeasurableSpace.comap Q inferInstance]=ᵐ[ν] fun z=>post (κ (S z.1)) R b χ p h (O z) F+T (O z):=by
  intro O Q ν κ iT
  have mO:Measurable O:=by
    have hRE:Measurable (fun z:A×E=>R z.1):=mR.comp measurable_fst
    dsimp only [O,VisitTerminalMarkedBayes.center]
    exact (measurable_const.smul ((measurable_fst.comp hRE).add (measurable_const.smul (measurable_snd.comp hRE)))).add (measurable_const.smul measurable_snd)
  have mQ:Measurable Q:=(mS.comp measurable_fst).prodMk mO
  have mT':StronglyMeasurable[MeasurableSpace.comap Q inferInstance] (T ∘ O):=(mT.comp measurable_snd).stronglyMeasurable.comp_measurable
    (show Measurable[MeasurableSpace.comap Q inferInstance] Q from Measurable.of_comap_le le_rfl)
  have e:ν[T ∘ O|MeasurableSpace.comap Q inferInstance]=T ∘ O:=condExp_of_stronglyMeasurable mQ.comap_le mT' iT
  have A₀:=VisitTerminalTrueSidePosterior.original μ S mS R mR F mF iF hv
  exact (condExp_add (m:=MeasurableSpace.comap Q inferInstance) (iF.comp_fst _) iT).trans (A₀.add e.eventuallyEq)

omit [StandardBorelSpace A] [Nonempty A] in
theorem posterior_add (μ:Measure A)[IsProbabilityMeasure μ](R:A→E×E)(mR:Measurable R)
    {b χ p h:ℝ}(hv:0<var b χ p h)(F:A→ℝ)(mF:Measurable F)(iF:Integrable F μ)(t:ℝ)(o:E):
    post μ R b χ p h o (fun a=>F a+t)=post μ R b χ p h o F+t:=by
  have H:=lin μ R mR hv o F (fun _=>1) mF measurable_const iF (integrable_const _) 1 t
  have h1:post μ R b χ p h o (fun _=>1)=1:=div_self (denom R mR hv o).ne'
  simpa only [one_mul,mul_one,h1] using H

/-- Transport an observed-score equality to the fixed-side Lebesgue representative.
No pointwise statement about arbitrary versions of a conditional expectation is assumed. -/
theorem identify (μ:Measure A)[IsProbabilityMeasure μ](S:A→Θ)(mS:Measurable S)
    (R:A→E×E)(mR:Measurable R){b χ p h:ℝ}(hv:0<var b χ p h)
    (F G:A→ℝ)(mF:Measurable F)(mG:Measurable G)(iF:Integrable F μ)(iG:Integrable G μ)(T:E→ℝ)(mT:Measurable T):
    let O:=fun z:A×E=>VisitTerminalMarkedBayes.center b h (R z.1)+Real.sqrt (var b χ p h) • z.2
    let Q:=fun z:A×E=>(S z.1,O z)
    let ν:=μ.prod (stdGaussian E)
    let κ:=condDistrib id S μ
    Integrable (T ∘ O) ν →
    ν[fun z=>F z.1|MeasurableSpace.comap Q inferInstance]=ᵐ[ν] ν[fun z=>G z.1+T (O z)|MeasurableSpace.comap Q inferInstance] →
    (fun z=>post (κ (S z.1)) R b χ p h (O z) F)=ᵐ[ν]
      fun z=>post (κ (S z.1)) R b χ p h (O z) G+T (O z):=by
  intro O Q ν κ iT e
  exact (VisitTerminalTrueSidePosterior.original μ S mS R mR F mF iF hv).symm.trans
    (e.trans (old_add_read μ S mS R mR hv G mG iG T mT iT))
end
end ColdStartV13.VisitTerminalAffineReadVersion
#print axioms ColdStartV13.VisitTerminalAffineReadVersion.identify

namespace ColdStartV13.VisitTerminalAffineReadVersion
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalOriginalRead ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalNativeMarks ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalReadGeometry
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open scoped ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 850000
/-- Pull two genuine conditional marks of the original one-row tape back to
the exact linear split. This uses equality of conditioning sigma-algebras,
not merely equality in law of the observations. -/
theorem raw_eq {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ]
    (e l n:C m)(χ p h:ℝ)(F G:Tape (Space d) (C m) (Space d)→ℝ)(mF:Measurable F)(mG:Measurable G)
    (iF:Integrable F (tapeLaw μ))(iG:Integrable G (tapeLaw μ)):
    let b:=gain p
    let R:=pair (d:=d) e l
    let O:=fun z:Raw m d=>VisitTerminalMarkedBayes.center b h (R z.1)+Real.sqrt (var b χ p h) • z.2
    let ν:=(μ.prod (stdGaussian (Space d))).prod (stdGaussian (Space d))
    let T:=read (S:=Space d) (E:=Space d) n (path l e χ p h)
    let Q:=fun z:Raw m d=>(side n z.1,O z)
    (tapeLaw μ)[F|MeasurableSpace.comap T inferInstance]=ᵐ[tapeLaw μ] (tapeLaw μ)[G|MeasurableSpace.comap T inferInstance] →
    ν[F ∘ pack m d|MeasurableSpace.comap Q inferInstance]=ᵐ[ν] ν[G ∘ pack m d|MeasurableSpace.comap Q inferInstance]:=by
  intro b R O ν T Q eq
  let P:=pack m d
  let L:((Space d×Space d)×Space d)≃ᵐ(Space d×(Space d×Space d)):=MeasurableEquiv.prodAssoc
  have hw:T ∘ P=L ∘ Q:=by
    funext z
    exact readout e l n χ p h z.1 z.2
  have hM:(inferInstance:MeasurableSpace (Space d×(Space d×Space d))).comap (T ∘ P)=(inferInstance:MeasurableSpace ((Space d×Space d)×Space d)).comap Q:=by
    rw [hw,←MeasurableSpace.comap_comp,L.measurableEmbedding.comap_eq]
  have mp:MeasurePreserving P ν (tapeLaw μ):=⟨P.continuous.measurable,rfl⟩
  have H (V:Tape (Space d) (C m) (Space d)→ℝ)(mV:Measurable V)(iV:Integrable V (tapeLaw μ)):
      ν[V ∘ P|MeasurableSpace.comap Q inferInstance]=ᵐ[ν] (fun z=>(tapeLaw μ)[V|MeasurableSpace.comap T inferInstance] (P z)):=by
    rw [←hM]
    exact VisitTerminalTrueSidePosterior.back ν (tapeLaw μ) P mp T T.continuous.measurable V mV iV
  exact (H F mF iF).trans ((mp.quasiMeasurePreserving.ae_eq_comp eq).trans (H G mG iG).symm)
end
end ColdStartV13.VisitTerminalAffineReadVersion
#print axioms ColdStartV13.VisitTerminalAffineReadVersion.raw_eq

namespace ColdStartV13.VisitTerminalLowerScalarMatch
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalReadGeometry ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalSpatialMotion
open ColdStartV13.VisitTerminalNativeMarks ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.ExponentialSquareMoment ColdStartV13.ComparisonMomentStep
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitTerminalOriginalRead ColdStartV13.VisitTerminalOriginalMarks
open ColdStartV13.VisitTerminalStrongMom ColdStartV13.VisitTerminalKernelContinuity ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open ColdStartV13.VisitTerminalAffineReadVersion ColdStartV13.VisitTerminalCommonNativeRates
open ColdStartV13.VisitTerminalPaidField ColdStartV13.VisitTerminalRowMarkMoments ColdStartV13.VisitTerminalActualScalarTransport
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 850000

/-- A literal equality of the two native conditioned momentum representatives on a
SINGLE fixed (Y,N)-marginal by output Lebesgue measure. No independence of old
Y and the remaining momentum array is assumed. This measure does not depend on h. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)(hf:ContDiff ℝ 2 f)(hpos:∀z,0<f z)
    (h4:fourth μ f≠⊤)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){h p:ℝ}(hh:0≤h)(hp:10≤p)(hhp:h≤1/p)(q:Space d):
    let A:=VisitTerminalFrozenSide.Z m d
    let ν:=μ.prod (stdGaussian (Space d))
    let e:=act η
    let l:=ldir η
    let R:=pair (d:=d) e l
    let S:=side (d:=d) (ncol η i)
    let κ:=condDistrib id S ν
    let Z:=fun a:A=>raw f l q a.1
    let F:=fun a:A=>raw f (e-l) q a.1
    let b:=gain p
    let χ:=(rho η)⁻¹^2
    ∀ᵐ z ∂(ν.map S).prod (volume:Measure (Space d)),
      b*(post (κ z.1) R b χ p h z.2 Z+(1+h)*post (κ z.1) R b χ p h z.2 F)=
      inner ℝ q z.2+VisitTerminalActualScalarTransport.normal (κ z.1) R b χ p h q z.2:=by
  intro A ν e l R S κ Z F b χ
  let E:=Space d
  let B:=Tape E (C m) E
  let v:=var b χ p h
  have hp0:0<p:=by linarith
  have hh1:h≤1/10:=hhp.trans ((div_le_div_iff₀ hp0 (by norm_num:0<(10:ℝ))).2 (by linarith))
  have hwin:h*(p+2)≤3/2:=by have h:= (le_div_iff₀ hp0).1 hhp;nlinarith
  obtain ⟨_,_,_,_,_,_,hχ,hχ'⟩:=dirs η i hη
  have huse:=VisitTerminalJointFactor.usable hχ hχ' hh hh1 hp hwin
  have hb:0<b:=VisitTerminalJointFactor.gain_pos hp0
  have hv:0<v:=mul_pos (sq_pos_of_pos hb) huse
  let t:=path l e χ p h
  let Q:=pack m d
  let γ:=stdGaussian E
  let O:=fun z:Raw m d=>VisitTerminalMarkedBayes.center b h (R z.1)+Real.sqrt v • z.2
  let F₀:=fun x:B=>b*(source (oldDen f) x q l+(1+h)*source (oldDen f) x q (e-l))
  let F₁:=fun x:B=>inner ℝ q (line t x)-t.2⁻¹*inner ℝ q x.2.2
  let F₂:=fun a:A=>b*(Z a+(1+h)*F a)
  let X:=fun a:A=>v⁻¹*inner ℝ q (VisitTerminalMarkedBayes.center b h (R a))
  let T:=fun o:E=>(1-v⁻¹)*inner ℝ q o
  have hF₁:Continuous F₁:=by dsimp [F₁];fun_prop
  have hD:=((regular f hf hpos).1.log (fun a=>((regular f hf hpos).2 a).ne')).continuous_fderiv (by norm_num)
  have hmS (r:C m):Continuous (fun x:B=>source (oldDen f) x q r):=by
    change Continuous (fun x:B=>fderiv ℝ (Real.log ∘ oldDen f) (old x) (0,(innerSL ℝ r).smulRight q)+inner ℝ q (x.2.1 r))
    fun_prop
  have hF₀:Continuous F₀:=(continuous_const.mul ((hmS l).add (continuous_const.mul (hmS (e-l)))))
  have i₀:Integrable F₀ (tapeLaw μ):=((src μ hm f hf hpos h4 q l).add ((src μ hm f hf hpos h4 q (e-l)).const_mul (1+h))).const_mul b
  have i₁:Integrable F₁ (tapeLaw μ):=(((innerSL ℝ q).comp (line t)).integrable_comp (first (moment μ hm))).sub
    ((((innerSL ℝ q).comp extra).integrable_comp (first (moment μ hm))).const_mul _)
  have orig:=VisitTerminalStrongMom.momentum μ hm f hμ hf hpos h4 η i hη hh hh1 hp hwin q
  have eq:=raw_eq μ e l (ncol η i) χ p h F₀ F₁ hF₀.measurable hF₁.measurable i₀ i₁ orig
  have e₀:F₀ ∘ Q=fun z:Raw m d=>F₂ z.1:=by funext z;dsimp only [F₀,Function.comp_apply,Q];rw [source_raw f hf hpos,source_raw f hf hpos]
  have e₁:F₁ ∘ Q=fun z:Raw m d=>X z.1+T (O z):=by
    funext z
    have hO:line t (Q z)=O z:=congrArg (fun s:Space d×(Space d×Space d)=>s.2.2) (readout e l (ncol η i) χ p h z.1 z.2)
    have hz:(Q z).2.1 e=(R z.1).1:=erase z.1 z.2 e
    have hz':(Q z).2.1 (e-l)=(R z.1).2:=erase z.1 z.2 (e-l)
    have hgauss:inner ℝ q (VisitTerminalKernelContinuity.sp b χ p h ((Q z).2.1 e,(Q z).2.1 (e-l)) (line t (Q z)))= -t.2⁻¹ *inner ℝ q (Q z).2.2:=by
      rw [(VisitTerminalGaussianImpulse.same (Q z) e l hp0 huse).2,real_inner_smul_right]
    change inner ℝ q (line t (Q z))-t.2⁻¹*inner ℝ q (Q z).2.2=_
    rw [sub_eq_add_neg,show -(t.2⁻¹*inner ℝ q (Q z).2.2)= -t.2⁻¹*inner ℝ q (Q z).2.2 by ring,←hgauss,hO,hz,hz']
    simp only [VisitTerminalKernelContinuity.sp,VisitTerminalRowLikelihood.residual,real_inner_smul_right,inner_sub_right,X,T,VisitTerminalMarkedBayes.center,v]
    ring
  have hR:Continuous R:=R.continuous
  have hAbs:Continuous (absScore f):=(hf.log (fun z=>(hpos z).ne')).continuous_fderiv (by norm_num)
  have rawC(r:C m):Continuous (fun a:State d (m+1)×Space d=>raw f r q a.1):=by dsimp [raw];fun_prop
  have hrI(r:C m):Integrable (fun a:A=>raw f r q a.1) ν:=((rawFour μ hm f hf hpos h4 r q).integrable (by norm_num)).comp_fst _
  have cX:Continuous X:=by dsimp [X,VisitTerminalMarkedBayes.center];fun_prop
  have cT:Continuous T:=by dsimp [T];fun_prop
  let L:A→L[ℝ]E:=b • ((ContinuousLinearMap.fst ℝ E E).comp R+h • (ContinuousLinearMap.snd ℝ E E).comp R)
  let Lo:Raw m d→L[ℝ]E:=L.comp (ContinuousLinearMap.fst ℝ A E)+Real.sqrt v • ContinuousLinearMap.snd ℝ A E
  have momν:HasMoment ν:=prod_hasMoment hm (std_hasMoment (E:=Space d))
  have iX:Integrable X ν:=(((innerSL ℝ q).comp L).integrable_comp (first momν)).const_mul _
  have iT:Integrable (T ∘ O) (ν.prod γ):=(((innerSL ℝ q).comp Lo).integrable_comp (first (prod_hasMoment momν (std_hasMoment (E:=Space d))))).const_mul _
  have mF:Measurable F₂:=(continuous_const.mul ((rawC l).add (continuous_const.mul (rawC (e-l))))).measurable
  have iF:Integrable F₂ ν:=((hrI l).add ((hrI (e-l)).const_mul (1+h))).const_mul b
  have eo:=identify ν S S.continuous.measurable R hR.measurable hv F₂ X mF cX.measurable iF iX T cT.measurable iT (e₀ ▸ e₁ ▸ eq)
  let a:=ν.map S
  have mP(g:A→ℝ)(mg:Measurable g):Measurable (fun x:(Space d×Space d)×E=>post (κ x.1) R b χ p h x.2 g):=
    (VisitTerminalSideBayes.measurable_post κ R hR.measurable g mg b χ p).comp (show Measurable (fun x:(Space d×Space d)×E=>((x.1,h),x.2)) by fun_prop)
  have eLeb:=remove_noise ν S S.continuous.measurable R hR.measurable hv _ _ (mP F₂ mF) ((mP X cX.measurable).add (cT.measurable.comp measurable_snd)) eo
  have fi(g:A→ℝ)(mg:Measurable g)(ig:Integrable g ν):∀ᵐ z∂a.prod (volume:Measure E),Integrable g (κ z.1):=
    (Measure.quasiMeasurePreserving_fst (μ:=a) (ν:=(volume:Measure E))).ae (fibres ν S S.continuous.measurable g mg ig)
  filter_upwards [eLeb,fi Z (rawC l).measurable (hrI l),fi F (rawC (e-l)).measurable (hrI (e-l)),fi X cX.measurable iX] with z he hZ hF hX
  let P:=post (κ z.1) R b χ p h z.2
  have split:P F₂=b*P Z+(b*(1+h))*P F:=by
    have ev:F₂=fun a=>b*Z a+(b*(1+h))*F a:=funext (fun a=>by dsimp [F₂];ring)
    rw [ev];exact lin (κ z.1) R hR.measurable hv z.2 Z F (rawC l).measurable (rawC (e-l)).measurable hZ hF b (b*(1+h))
  have pn:VisitTerminalActualScalarTransport.normal (κ z.1) R b χ p h q z.2=P X + (-v⁻¹*inner ℝ q z.2):=by
    have hpt(a:A):VisitTerminalPosteriorMixedMass.s b χ p h z.2 q (R a)=X a+(-v⁻¹*inner ℝ q z.2):=by
      dsimp only [VisitTerminalPosteriorMixedMass.s,VisitTerminalKernelContinuity.sp,VisitTerminalRowLikelihood.residual,X,VisitTerminalMarkedBayes.center,v]
      rw [real_inner_smul_left,inner_sub_left,real_inner_comm z.2 q,real_inner_comm (b • ((R a).1 + h • (R a).2)) q];ring
    unfold VisitTerminalActualScalarTransport.normal;simp_rw [hpt]
    exact posterior_add (κ z.1) R hR.measurable hv X cX.measurable hX _ _
  change P F₂=P X+T z.2 at he
  change b*(P Z+(1+h)*P F)=_
  rw [pn]
  rw [split] at he
  dsimp only [T] at he
  linarith
end
end ColdStartV13.VisitTerminalLowerScalarMatch
#print axioms ColdStartV13.VisitTerminalLowerScalarMatch.actual
