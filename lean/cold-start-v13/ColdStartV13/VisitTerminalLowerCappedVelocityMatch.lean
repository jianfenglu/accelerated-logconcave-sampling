import ColdStartV13.VisitTerminalLowerCappedScalarMatch
namespace ColdStartV13.VisitTerminalLowerCappedVelocityMatch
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

/-- Exact conditional physical h-velocity is the original projected mark
times the positive gain, all the way through the full capped #89 window.
The same fixed-(Y,N) Haar observed representative is used on both sides. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)(hf:ContDiff ℝ 2 f)(hpos:∀z,0<f z)
    (h4:fourth μ f≠⊤)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    {h p:ℝ}(hh:0≤h)(hh1:h≤1/10)(hp:10≤p)(hwin:h*(p+2)≤3/2)(q:Space d):
    let A:=VisitTerminalFrozenSide.Z m d
    let ν:=μ.prod (stdGaussian (Space d))
    let e:=act η
    let l:=ldir η
    let R:=pair (d:=d) e l
    let S:=side (d:=d) (ncol η i)
    let κ:=condDistrib id S ν
    let F:=fun a:A=>raw f (e-l) q a.1
    let b:=gain p
    let χ:=(rho η)⁻¹^2
    ∀ᵐ z ∂(ν.map S).prod (volume:Measure (Space d)),
      post (κ z.1) R b χ p h z.2 (fun a=>inner ℝ q (vel b χ p h (R a) z.2))=
        b*post (κ z.1) R b χ p h z.2 F:=by
  intro A ν e l R S κ F b χ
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
  let V:=line (S:=E) (E:=E) (speed l e χ p h)
  let Fa:=fun x:B=>b*source (oldDen f) x q (e-l)
  let Va:=fun x:B=>inner ℝ q (V x)
  let Fc:=fun a:A=>b*F a
  let c:=dvar b χ h/(2*v)
  let X:=fun a:A=>inner ℝ q (b • (R a).2-c • VisitTerminalMarkedBayes.center b h (R a))
  let T:=fun o:E=>c*inner ℝ q o
  have cV:Continuous Va:=by dsimp only [Va,V];exact ((innerSL ℝ q).comp (line _)).continuous
  have cS:Continuous (fun x:B=>source (oldDen f) x q (e-l)):=by
    change Continuous (fun x:B=>fderiv ℝ (Real.log ∘ oldDen f) (old x) (0,(innerSL ℝ (e-l)).smulRight q)+inner ℝ q (x.2.1 (e-l)))
    have :=((regular f hf hpos).1.log (fun a=>((regular f hf hpos).2 a).ne')).continuous_fderiv (by norm_num)
    fun_prop
  have iV:Integrable Va (tapeLaw μ):=((innerSL ℝ q).comp (line _)).integrable_comp (first (moment μ hm))
  have iFa:Integrable Fa (tapeLaw μ):=(src μ hm f hf hpos h4 q (e-l)).const_mul _
  have orig:=VisitTerminalStrongMom.velocity μ hm f hμ hf hpos h4 η i hη hh hh1 hp hwin q
  have eq:=raw_eq μ e l (ncol η i) χ p h Fa Va (continuous_const.mul cS).measurable cV.measurable iFa iV orig.symm
  have eF:Fa ∘ Q=fun z:Raw m d=>Fc z.1:=by
    funext z
    dsimp only [Fa,Fc,F,Function.comp_apply,Q]
    rw [source_raw f hf hpos]
  have eV:Va ∘ Q=fun z:Raw m d=>X z.1+T (O z):=by
    funext z
    have hO:line t (Q z)=O z:=congrArg (fun s:E×(E×E)=>s.2.2) (readout e l (ncol η i) χ p h z.1 z.2)
    have hz:(Q z).2.1 e=(R z.1).1:=erase z.1 z.2 e
    have hz':(Q z).2.1 (e-l)=(R z.1).2:=erase z.1 z.2 (e-l)
    change inner ℝ q (line (speed l e χ p h) (Q z))=_
    rw [←(VisitTerminalGaussianImpulse.same (Q z) e l hp0 huse).1]
    change inner ℝ q (vel b χ p h ((Q z).2.1 e,(Q z).2.1 (e-l)) (line t (Q z)))=_
    rw [hO,hz,hz']
    dsimp only [vel,VisitTerminalMarkedBayes.center,X,T,c,v]
    simp only [real_inner_smul_right,inner_sub_right,inner_add_right]
    ring
  have mR:Measurable R:=R.continuous.measurable
  have mS:Measurable S:=S.continuous.measurable
  have hAbs:Continuous (absScore f):=(hf.log (fun z=>(hpos z).ne')).continuous_fderiv (by norm_num)
  have rawC(r:C m):Continuous (fun a:State d (m+1)×Space d=>raw f r q a.1):=by dsimp [raw];fun_prop
  have cF:Continuous F:=rawC (e-l)
  have cX:Continuous X:=by dsimp [X,VisitTerminalMarkedBayes.center];fun_prop
  have cT:Continuous T:=by dsimp [T];fun_prop
  have iF:Integrable F ν:=((rawFour μ hm f hf hpos h4 (e-l) q).integrable (by norm_num)).comp_fst _
  let Rd: A→L[ℝ]E:= (ContinuousLinearMap.snd ℝ E E).comp R
  let R0: A→L[ℝ]E:=b • ((ContinuousLinearMap.fst ℝ E E).comp R+h • Rd)
  let Ro: Raw m d→L[ℝ]E:=R0.comp (ContinuousLinearMap.fst ℝ A E)+Real.sqrt v • ContinuousLinearMap.snd ℝ A E
  have M:HasMoment ν:=prod_hasMoment hm (std_hasMoment (E:=E))
  have iX:Integrable X ν:=((innerSL ℝ q).comp (b • Rd-c • R0)).integrable_comp (first M)
  have iT:Integrable (T ∘ O) (ν.prod γ):=(((innerSL ℝ q).comp Ro).integrable_comp
    (first (prod_hasMoment M (std_hasMoment (E:=E))))).const_mul _
  have cFc:Continuous Fc:=continuous_const.mul cF
  have eo:=identify ν S mS R mR hv Fc X cFc.measurable cX.measurable (iF.const_mul _) iX T cT.measurable iT (eF ▸ eV ▸ eq)
  have mP(g:A→ℝ)(mg:Measurable g):Measurable (fun z:(E×E)×E=>post (κ z.1) R b χ p h z.2 g):=
    (VisitTerminalSideBayes.measurable_post κ R mR g mg b χ p).comp (show Measurable (fun z:(E×E)×E=>((z.1,h),z.2)) by fun_prop)
  have eLeb:=remove_noise ν S mS R mR hv _ _ (mP Fc cFc.measurable) ((mP X cX.measurable).add (cT.measurable.comp measurable_snd)) eo
  have fi(g:A→ℝ)(mg:Measurable g)(ig:Integrable g ν):∀ᵐ z∂(ν.map S).prod (volume:Measure E),Integrable g (κ z.1):=
    (Measure.quasiMeasurePreserving_fst (μ:=ν.map S) (ν:=(volume:Measure E))).ae (fibres ν S mS g mg ig)
  filter_upwards [eLeb,fi F cF.measurable iF,fi X cX.measurable iX] with z he hF hX
  let P:=post (κ z.1) R b χ p h z.2
  have H:(fun a:A=>inner ℝ q (vel b χ p h (R a) z.2))=(fun a=>X a+T z.2):=by
    funext a
    dsimp [vel,X,T,c,v]
    simp only [real_inner_smul_right,inner_sub_right,inner_add_right]
    ring
  have Fp:P Fc=b*P F:=by
    unfold Fc
    simpa only [zero_mul,add_zero] using lin (κ z.1) R mR hv z.2 F (fun _=>0) cF.measurable measurable_const hF
      (integrable_const _) b 0
  change P Fc=P X+T z.2 at he
  change P _=b*P F
  have addP:P (fun a=>X a+T z.2)=P X+T z.2:=posterior_add (κ z.1) R mR hv X cX.measurable hX (T z.2) z.2
  rw [H,addP,←he,Fp]
end
end ColdStartV13.VisitTerminalLowerCappedVelocityMatch
#print axioms ColdStartV13.VisitTerminalLowerCappedVelocityMatch.actual
