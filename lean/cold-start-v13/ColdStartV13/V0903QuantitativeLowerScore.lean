import ColdStartV13.V0903QuantitativeSecondJet
import ColdStartV13.VisitTerminalNativeUpperScores
import ColdStartV13.VisitTerminalOriginalPhaseVectors
import ColdStartV13.VisitTerminalNativeWholeScoreVectorProjection
import ColdStartV13.VisitTerminalSecondProjectionActual
import ColdStartV13.PolynomialMoment

/-! Regression of the exact discarded relative score on the original
two-noise tape, before shearing down to (x,O). In particular no premise
identifies an old mark with a lower score or bounds the KL loss. -/
namespace ColdStartV13.V0903QuantitativeLowerScore
open Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalPaddedFrame (C act ldir ncol dirs)
open VisitTerminalOriginalRead (Raw pack)
open VisitTerminalNativePacking (chart)
open VisitTerminalNativeLikelihood (oldDen)
open VisitTerminalGaussianScore (old den source)
open VisitTerminalSpatialMotion (Tape read)
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitTerminalOriginalMarks (source_raw pos_raw)
open VisitTerminalRowMarkMoments (idFour)
open VisitPostChartFourthTransport (fourth)
open VisitComplementDensity (pairDensity stdDensity stdDensity_pos stdDensity_contDiff)
open VisitTerminalShearFibreScore (relativeJoint)
open VisitTerminalSecondProjectionActual (Q)
open RelativeDeBruijn (densityLaw)
open ExponentialSquareMoment (HasMoment map_lipschitz)
open ComparisonMomentStep (prod_hasMoment std_hasMoment)
open V0903QuantitativeSecondJet (tangent base)
open scoped ContDiff RealInnerProductSpace Gradient ENNReal MeasureTheory
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "O" => X×(X×X)
local notation "A" => Raw m d
local notation "γ" => stdGaussian X

def vector (F:O→ℝ) (J:X→ℝ) (c:ℝ) (w:O) : X :=
  (toDual ℝ X).symm ((fderiv ℝ (relativeJoint F J) w).comp (Q («O»:=X) c))

def kept (n e:C m) (b σ:ℝ):A→L[ℝ]O:=
  (read («S»:=X) (E:=X) n (b • e,σ)).comp (chart m d).toContinuousLinearMap

set_option maxHeartbeats 1600000 in
theorem actual (μ:Measure S)[IsProbabilityMeasure μ](hm:HasMoment μ) (f:S→ℝ)
    (lf:μ=densityLaw (vol d (m+1)) f)(df:ContDiff ℝ 2 f)(pf:∀z,0<f z)(h4:fourth μ f≠⊤)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128)(b σ c:ℝ)
    (F:O→ℝ)(cf:ContDiff ℝ 2 F)(pF:∀z,0<F z)
    (J:X→ℝ)(dj:Differentiable ℝ J){L:NNReal}(lj:LipschitzWith L (gradient J))
    {K:ℝ}(_hK:0≤K)(r:ℕ)(bd:∀w,‖fderiv ℝ (log ∘ F) w‖≤K*(1+‖w‖)^r):
    let n:=ncol η i
    let e:=act η
    let T:=kept (d:=d) n e b σ
    let P:=(μ.prod γ).prod γ
    let N:=(volume:Measure X).prod ((volume:Measure X).prod volume)
    let M:=fun z:A=>momentum f n z.1.1-c • position f J z.1.1
    P.map T=densityLaw N F →
    MemLp M 2 P ∧ P[M|MeasurableSpace.comap T inferInstance]=ᵐ[P] vector F J c ∘ T:=by
  intro n e T P N M law
  let mr:=(vol d (m+1)).prod (volume : Measure X)
  let mh:=mr.prod (volume:Measure X)
  let f₀:=pairDensity (E:=X) f
  let p:=pairDensity (E:=X) f₀
  let : (vol d (m+1)).IsAddHaarMeasure:=by unfold vol;infer_instance
  let : mr.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let : mh.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let : N.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  have f₀reg:ContDiff ℝ 2 f₀:=(df.comp contDiff_fst).mul (stdDensity_contDiff.comp contDiff_snd)
  have f₀pos(w):0<f₀ w:=mul_pos (pf _) (stdDensity_pos _)
  have dP:ContDiff ℝ 2 p:=(f₀reg.comp contDiff_fst).mul (stdDensity_contDiff.comp contDiff_snd)
  have pP(w):0<p w:=mul_pos (f₀pos _) (stdDensity_pos _)
  have app {Y:Type}[MeasurableSpace Y] (ν:Measure Y)[SFinite ν] (g:Y→ℝ)(mg:Measurable g)(pg:∀z,0<g z):
      (densityLaw ν g).prod γ=densityLaw (ν.prod (volume:Measure X)) (pairDensity g):=by
    rw [VisitComplementDensity.stdGaussian_eq_densityLaw]
    unfold densityLaw
    rw [prod_withDensity mg.ennreal_ofReal stdDensity_contDiff.continuous.measurable.ennreal_ofReal]
    exact withDensity_congr_ae (ae_of_all _ (fun z=>(ENNReal.ofReal_mul (pg z.1).le).symm))
  have oldLaw:P=densityLaw mh p:=by
    have q: μ.prod γ=densityLaw mr f₀:=(congrArg (fun u:Measure S=>u.prod γ) lf).trans
      (app (vol d (m+1)) f df.continuous.measurable pf)
    exact (congrArg (fun u:Measure (S×X)=>u.prod γ) q).trans (app mr f₀ f₀reg.continuous.measurable f₀pos)
  let : IsProbabilityMeasure (densityLaw mh p):=oldLaw ▸ (inferInstanceAs (IsProbabilityMeasure P))
  have ep:p=den (oldDen f) ∘ chart m d:=by
    funext z
    change f₀ z.1*stdDensity z.2=oldDen f (old (pack m d z))*stdDensity z.2
    rw [←VisitTerminalNativeLikelihood.same]
    unfold oldDen
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hd0:=VisitTerminalNativeLikelihood.regular f df pf
  have dG:=VisitTerminalGaussianScore.diff («S»:=X) (C:=C m) (E:=X) _ (hd0.1.differentiable (by norm_num))
  have pg0:=VisitTerminalGaussianScore.positive («S»:=X) (C:=C m) (E:=X) _ hd0.2
  have vf:=VisitTerminalOriginalPhaseVectors.actual μ hm f df pf h4 J lj
  have iM₀ : MemLp (fun z:S=>momentum f n z-c • position f J z) 2 μ:=
    ((vf.1 n).2.sub (vf.2.2.2.2.const_smul c)).mono_exponent (by norm_num)
  have iM : MemLp M 2 P:=(iM₀.comp_measurePreserving (f:=Prod.fst) measurePreserving_fst).comp_measurePreserving
    (f:=Prod.fst) measurePreserving_fst
  have mP:HasMoment P:=prod_hasMoment (prod_hasMoment hm std_hasMoment) std_hasMoment
  have mQ:=map_lipschitz T.lipschitzWith mP
  have msQ:HasMoment (densityLaw N F):=law ▸ mQ
  let : IsProbabilityMeasure (densityLaw N F):=law ▸ (Measure.isProbabilityMeasure_map_iff
    T.continuous.measurable.aemeasurable).2 (inferInstanceAs (IsProbabilityMeasure P))
  have hne:inner ℝ n e=0:=(real_inner_comm e n).trans (dirs η i mass).2.2.2.2.1
  have hnn:inner ℝ n n=1:=(dirs η i mass).2.2.2.2.2.1
  have Rg:=cf.log (fun w=>(pF w).ne')
  have hG:Continuous (gradient J):=lj.continuous
  have mby(w:O): ‖gradient J w.1‖≤‖gradient J 0‖+L*‖w‖:=by
    have g:=lj.norm_sub_le w.1 0
    rw [sub_zero] at g
    calc
      _≤‖gradient J w.1-gradient J 0‖+‖gradient J 0‖:=norm_le_norm_sub_add _ _
      _≤L*‖w‖+‖gradient J 0‖:=add_le_add
        (g.trans (mul_le_mul_of_nonneg_left (show ‖w.1‖≤‖w‖ from le_max_left _ _) L.coe_nonneg)) le_rfl
      _= _:=add_comm _ _
  have dj1 : Continuous (fderiv ℝ J):=by
    rw [←toDual_comp_gradient]
    exact (toDual ℝ X).continuous.comp lj.continuous
  refine ⟨iM,?_⟩
  have tests (q:X) : P[(fun z=>inner ℝ (M z) q)|MeasurableSpace.comap T inferInstance]=ᵐ[P]
      fun z=>inner ℝ (vector F J c (T z)) q:=by
    let a:=(chart m d).symm (tangent n c q)
    let v:O:=(-c • q,q,0)
    let B:=base J c q
    let U:=fun z:A=>inner ℝ (M z) q
    let W:=fun z:O=>fderiv ℝ (log ∘ F) z v+B z
    have mB:Continuous B:=by unfold B base;fun_prop
    have mW:Continuous W:=((Rg.continuous_fderiv (by norm_num)).clm_apply continuous_const).add mB
    have ia:Integrable U P:=by
      apply ((innerSL ℝ q).integrable_comp (iM.integrable (by norm_num))).congr
      exact ae_of_all _ fun z=>real_inner_comm (M z) q
    have bQ : Integrable B (densityLaw N F):=by
      have i0:=VisitTerminalNativeMarks.first msQ
      have iG:Integrable (fun z:O=>gradient J z.1) (densityLaw N F):=
        ((integrable_const (‖gradient J 0‖)).add (i0.norm.const_mul L)).mono'
          (hG.comp continuous_fst).aestronglyMeasurable (ae_of_all _ mby)
      let readN:O→L[ℝ]X:=(fst ℝ X X).comp (snd ℝ X (X×X))
      have iN:=((innerSL ℝ q).comp readN).integrable_comp i0
      have iz:Integrable (fun z:O=>fderiv ℝ J z.1 q) (densityLaw N F):=by
        apply ((innerSL ℝ q).integrable_comp iG).congr
        exact ae_of_all _ (fun z=>(real_inner_comm (gradient J z.1) q).trans inner_gradient_left)
      exact iN.sub (iz.const_mul c)
    have iW:Integrable W (densityLaw N F):=by
      apply Integrable.add _ bQ
      apply PolynomialMoment.integrable_of_growth msQ ((Rg.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
        (C:=K*‖v‖) r
      exact ae_of_all _ fun w=>(fderiv ℝ (log ∘ F) w).le_opNorm v |>.trans
        (by simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right (bd w) (norm_nonneg v))
    have dirT:T a=v:=by
      change read n (b • e,σ) (chart m d ((chart m d).symm _))=_
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact V0903QuantitativeSecondJet.moved n e hnn hne b σ c q
    have src(z:A):U z=fderiv ℝ (log ∘ p) z a+B (T z):=by
      have hdpx:=(((dG.log (fun w=>(pg0 w).ne')) (chart m d z)).hasFDerivAt.comp z (chart m d).hasFDerivAt).fderiv
      rw [ep]
      change U z=fderiv ℝ ((fun w=>log (den (oldDen f) w)) ∘ ⇑(chart m d)) z a+B (T z)
      rw [hdpx]
      change U z=fderiv ℝ (log ∘ den (oldDen f)) _ ((chart m d) ((chart m d).symm _))+_
      rw [ContinuousLinearEquiv.apply_symm_apply]
      change U z = fderiv ℝ (log ∘ den (oldDen f)) (chart m d z) (tangent n c q) +
        base J c q (read n (b • e,σ) (chart m d z))
      rw [V0903QuantitativeSecondJet.source_test _ (hd0.1.differentiable (by norm_num)) hd0.2]
      have pm:=source_raw f df pf z n q
      have ps:=pos_raw f df pf z q (fun y=>inner ℝ (gradient J y) q)
      dsimp only [U,M]
      rw [inner_sub_left,real_inner_smul_left,VisitTerminalOriginalPhaseVectors.momentum_test,
        VisitTerminalOriginalPhaseVectors.position_test,←pm,←ps,inner_gradient_left]
      rfl
    have ce:=VisitTerminalUpperScoreRegression.true_score mh N p F (dP.differentiable (by norm_num)) pP
      (cf.differentiable (by norm_num)) pF T (oldLaw ▸ law) a B mB.measurable U W mW.measurable
      src (fun w=>by rw [dirT]) (oldLaw ▸ ia) iW bQ
    rw [←oldLaw] at ce
    filter_upwards [ce] with z hz
    change _=inner ℝ ((toDual ℝ X).symm _) q
    rw [toDual_symm_apply]
    change _=fderiv ℝ (relativeJoint F J) (T z) (-c • q,q,0)
    exact hz.trans (V0903QuantitativeSecondJet.observed_test F (cf.differentiable (by norm_num)) pF J dj c q (T z)).symm
  have vv:=VisitTerminalNativeBasisProjection.vectors P T M (iM.integrable (by norm_num))
    (vector F J c) 1 (fun j=>by simpa only [one_mul] using (tests (VisitActualMatrixAdjoint.std j)).symm)
  simpa only [one_smul,Function.comp_def] using vv.symm

end
end ColdStartV13.V0903QuantitativeLowerScore
#assert_standard_axioms ColdStartV13.V0903QuantitativeLowerScore.actual
