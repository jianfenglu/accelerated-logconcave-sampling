import ColdStartV13.VisitTerminalLowerScalarMatch
namespace ColdStartV13.VisitTerminalLowerCappedScalarMatch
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
Y and the remaining momentum array is assumed. This measure does not depend on h. The entire capped lower window is legal, including points beyond the live cut h≤1/p. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)(hf:ContDiff ℝ 2 f)(hpos:∀z,0<f z)
    (h4:fourth μ f≠⊤)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){h p:ℝ}(hh:0≤h)(hh1:h≤1/10)(hp:10≤p)(hwin:h*(p+2)≤3/2)(q:Space d):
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
end ColdStartV13.VisitTerminalLowerCappedScalarMatch
#print axioms ColdStartV13.VisitTerminalLowerCappedScalarMatch.actual
