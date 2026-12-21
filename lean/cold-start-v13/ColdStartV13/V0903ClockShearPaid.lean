import ColdStartV13.V0903ClockShearPositionPrice
import ColdStartV13.V0903ClockLowerPosition
import ColdStartV13.V0903ClockShearScore
import ColdStartV13.V0903ClockTameMoments
import ColdStartV13.V0903QuantitativeSecondPrice

/-! Finite-precision terminal position-score coupon on the original
two-noise tape. The observed densities are the ones from the time
calculation. The only quantitative terms are the full upper U/E charge
at p+2 and the actual KL drop. -/
namespace ColdStartV13.V0903ClockShearPaid
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace ContinuousLinearMap Real
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitNativeTraceRead (peek atom)
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitTerminalOriginalRead (Raw)
open VisitTerminalPaddedFrame (ncol act rho)
open VisitTerminalRankLift (gain)
open VisitTerminalFixedHClock (noiseSD)
open VisitTerminalCalibratedDirect (hi)
open VisitTerminalActualUpperLaw (pack unpack)
open VisitSubarrayCoordinates (spareCompletion)
open VisitSparePhysical (precisionGain observedColumn)
open V0903ClockShearVector (spatial)
open V0903QuantitativeLowerScore (kept)
open VisitJointPhaseWhite (Joint)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitFiniteGaussianProjection (TameRatio)
open VisitStackAuxiliaryBPObservedMarks (U)
open ExponentialSquareMoment (HasMoment map_lipschitz)
open ComparisonMomentStep (prod_hasMoment std_hasMoment)
open RelativeDeBruijn (densityLaw logRatio)
open GibbsCurvature (gibbs)
open scoped MeasureTheory ENNReal Gradient RealInnerProductSpace
noncomputable section
variable {d m:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "B" => X×(X×X)
local notation "A" => Raw m d
local notation "Q" => X×X
local notation "γ" => stdGaussian X

private theorem xscore (g:Q→ℝ)(tg:TameRatio g 1)(ν:Measure Q)(hm:HasMoment ν):
    Integrable (spatial g) ν:=by
  have me:Measurable (spatial g):=(toDual ℝ X).symm.continuous.measurable.comp
    (((compL ℝ X Q ℝ).flip (inl ℝ X X)).continuous.measurable.comp (measurable_fderiv ℝ _))
  obtain ⟨_,_,K,_,bk⟩:=VisitTerminalBetaTameLogGradient.actual g tg
  apply PolynomialMoment.integrable_of_growth hm me.aestronglyMeasurable (C:=K) 1
  apply ae_of_all;intro z
  have inj:‖inl ℝ X X‖≤1:=by
    apply opNorm_le_bound _ zero_le_one;intro w
    change ‖(w,(0:X))‖≤1*‖w‖
    simp
  change ‖(toDual ℝ X).symm ((fderiv ℝ (log ∘ g) z).comp _)‖≤_
  rw [(toDual ℝ X).symm.norm_map,pow_one]
  exact ((fderiv ℝ (log ∘ g) z).opNorm_comp_le _).trans <|
    (mul_le_mul_of_nonneg_left inj (norm_nonneg _)).trans (by rw [mul_one];exact bk z)

private theorem iforce (J:X→ℝ){a:NNReal}(lj:LipschitzWith a (gradient J))
    (ν:Measure B)(hm:HasMoment ν):Integrable (fun z:B=> -gradient J z.1) ν:=by
  apply PolynomialMoment.integrable_of_growth hm (lj.continuous.comp continuous_fst).neg.aestronglyMeasurable
    (C:=‖gradient J 0‖+a) 1
  apply ae_of_all;intro z
  change ‖-gradient J z.1‖≤(‖gradient J 0‖+(a:ℝ))*(1+‖z‖)^1
  rw [norm_neg,pow_one]
  have t:=lj.norm_sub_le z.1 0
  rw [sub_zero] at t
  have s:‖z.1‖≤‖z‖:=norm_fst_le _
  have e:‖gradient J z.1‖≤a*‖z‖+‖gradient J 0‖:=
    (show ‖gradient J z.1‖≤‖gradient J z.1-gradient J 0‖+‖gradient J 0‖ from
      by simpa only [sub_add_cancel] using norm_add_le (gradient J z.1-gradient J 0) (gradient J 0)).trans (add_le_add (t.trans (mul_le_mul_of_nonneg_left s a.coe_nonneg)) le_rfl)
  nlinarith only [e, mul_nonneg (norm_nonneg (gradient J 0)) (norm_nonneg z),a.coe_nonneg]

/-- Analytic score price on the two actual normalized Haar laws.
The lower position's finite square is the output of the original
three-row regression; no quantitative force or entropy input appears. -/
theorem normalized (J:X→ℝ)(dj:ContDiff ℝ 2 J)(cv:ConvexOn ℝ Set.univ J)
    (iz:Integrable (fun y=>exp (-J y)) volume){a:NNReal}(ha:0<a)(lj:LipschitzWith a (gradient J))
    (F R₀:B→ℝ)(cF:ContDiff ℝ 2 F)(pF:∀w,0<F w)(cR:ContDiff ℝ 2 R₀)(pR:∀w,0<R₀ w)
    (tR:TameRatio R₀ 1)(H:Q→ℝ)(pH:∀z,0<H z)(fac:∀y z,R₀ (y,z)=H z*exp (-J y))
    (g q:Q→ℝ)(cq:ContDiff ℝ 2 q)(pq:∀w,0<q w)(tq:TameRatio q 1):
    let v₀:=(volume:Measure X).prod ((volume:Measure X).prod volume)
    let v₁:=(volume:Measure X).prod (volume:Measure X)
    let P₀:=densityLaw v₀ F
    let R:=densityLaw v₀ R₀
    let Pₓ:=densityLaw v₁ g
    let Rₓ:=densityLaw v₁ q
    let A₀:=V0903ClockShearScoreRegression.retain (E:=X) (O:=X) (1/2)
    let W:=fun y:B=> -gradient J y.1
    let U₀:=spatial F-W
    IsProbabilityMeasure P₀ → HasMoment P₀ → R=(gibbs J).prod ((γ).prod γ) →
    P₀.map A₀=Pₓ → R.map A₀=Rₓ → V0903TimeScoreCoordinates.Domain («X»:=X) v₁ g q →
    klDiv P₀ R≠⊤ → MemLp U₀ 2 P₀ →
    (∫⁻x,ENNReal.ofReal (‖V0903TimeScoreCoordinates.mark (logRatio g q) (inl ℝ X X) x‖^2) ∂Pₓ)≤
      2*(∫⁻y,ENNReal.ofReal (‖U₀ y‖^2) ∂P₀)+
      ENNReal.ofReal (4*((a:ℝ)*(1/2))^2)*ENNReal.ofReal ((klDiv P₀ R).toReal-(klDiv Pₓ Rₓ).toReal):=by
  intro v₀ v₁ P₀ R Pₓ Rₓ A₀ W U₀ pr pM prior sheared sRef dom fin ui
  let :IsProbabilityMeasure P₀:=pr
  let ux:=spatial g-spatial q
  let :IsProbabilityMeasure (gibbs J):=GibbsCurvature.gibbs_probability iz
  let :IsProbabilityMeasure R:=by rw [prior];infer_instance
  let :IsProbabilityMeasure Pₓ:=sheared ▸ (Measure.isProbabilityMeasure_map_iff A₀.continuous.measurable.aemeasurable).2 inferInstance
  let :v₀.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let :v₁.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  have rM:HasMoment R:=(V0903ClockTameMoments.actual v₀ R₀ cR tR).1
  have pₓM:HasMoment Pₓ:=sheared ▸ map_lipschitz A₀.lipschitzWith pM
  have rₓM:HasMoment Rₓ:=sRef ▸ map_lipschitz A₀.lipschitzWith rM
  have im:MemLp (fun y:B=>y.2.1) 2 P₀:=by
    apply PolynomialMoment.memLp_two_of_growth pM (measurable_fst.comp measurable_snd).aestronglyMeasurable
      (C:=1) 1
    apply ae_of_all;intro y
    change ‖y.2.1‖≤1*(1+‖y‖)^1
    rw [one_mul,pow_one]
    exact ((norm_fst_le y.2).trans (norm_snd_le y)).trans (le_add_of_nonneg_left zero_le_one)
  have same:=V0903ClockShearScore.time_mark g q (dom.2.1.differentiable (by norm_num)) dom.1 (cq.differentiable (by norm_num)) pq
  have iu:Integrable ux Pₓ:=by
    have i:Integrable (V0903TimeScoreCoordinates.mark (logRatio g q) (inl ℝ X X)) Pₓ:=
      (dom.2.2.2.1 (inl ℝ X X)).integrable (by norm_num)
    rw [same] at i
    exact i
  have iq:=xscore q tq Pₓ pₓM
  have ig:Integrable (spatial g) Pₓ:=by simpa only [ux,sub_add_cancel] using iu.add iq
  have est:=V0903ClockShearPositionPrice.paired v₀ v₁ F R₀ g q (cF.differentiable (by norm_num)) pF
    (cR.differentiable (by norm_num)) pR (dom.2.1.of_le (by norm_num)) dom.1 (cq.of_le (by norm_num)) pq
    J (dj.of_le (by norm_num)) cv iz ha lj (by norm_num : (0:ℝ)<1/2) H pH fac γ
    prior sheared sRef (iforce J lj P₀ pM) (iforce J lj R rM) ui im fin ig (xscore q tq Rₓ rₓM)
  rw [same]
  exact est

theorem observed (μ:Measure S)[IsProbabilityMeasure μ](hm:HasMoment μ)(f:S→ℝ)
    (lf:μ=densityLaw (vol d (m+1)) f)(df:ContDiff ℝ 2 f)(pf:∀z,0<f z)
    (h4:VisitPostChartFourthTransport.fourth μ f≠⊤)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p)
    (J:X→ℝ)(dj:ContDiff ℝ 2 J)(cv:ConvexOn ℝ Set.univ J)
    (iz:Integrable (fun y=>exp (-J y)) volume){a:NNReal}(ha:0<a)(lj:LipschitzWith a (gradient J))
    (F R₀:B→ℝ)(cF:ContDiff ℝ 2 F)(pF:∀w,0<F w)(cR:ContDiff ℝ 2 R₀)(pR:∀w,0<R₀ w)
    (tR:TameRatio R₀ 1)(H:Q→ℝ)(pH:∀z,0<H z)(fac:∀y z,R₀ (y,z)=H z*exp (-J y))
    {K:ℝ}(hK:0≤K)(r:ℕ)(bd:∀w,‖fderiv ℝ (log ∘ F) w‖≤K*(1+‖w‖)^r)
    (g q:Q→ℝ)(cq:ContDiff ℝ 2 q)(pq:∀w,0<q w)(tq:TameRatio q 1):
    let v₀:=(volume:Measure X).prod ((volume:Measure X).prod volume)
    let v₁:=(volume:Measure X).prod (volume:Measure X)
    let P₀:=densityLaw v₀ F
    let R:=densityLaw v₀ R₀
    let Pₓ:=densityLaw v₁ g
    let Rₓ:=densityLaw v₁ q
    let T:=kept (d:=d) (ncol η i) (act η) (gain p) (noiseSD ((rho η)⁻¹^2) 0 p)
    let A₀:=V0903ClockShearScoreRegression.retain (E:=X) (O:=X) (1/2)
    let O:=hi (fun y:S=>y.1) (fun y j=>peek j.castSucc y) (peek (Fin.last m)) η (p+2)
    ((μ.prod γ).prod γ).map T=P₀ → R=(gibbs J).prod ((γ).prod γ) → P₀.map A₀=Pₓ → R.map A₀=Rₓ →
    V0903TimeScoreCoordinates.Domain («X»:=X) v₁ g q → klDiv P₀ R≠⊤ →
    (∫⁻x,ENNReal.ofReal (‖V0903TimeScoreCoordinates.mark (logRatio g q) (inl ℝ X X) x‖^2) ∂Pₓ)≤
      2*ENNReal.ofReal (VisitTerminalProjectedLaw.cost (μ.prod γ) O (position f J ∘ Prod.fst))+
      ENNReal.ofReal (4*((a:ℝ)*(1/2))^2)*ENNReal.ofReal ((klDiv P₀ R).toReal-(klDiv Pₓ Rₓ).toReal):=by
  intro v₀ v₁ P₀ R Pₓ Rₓ T A₀ O law prior sheared sRef dom fin
  let B₀:=(μ.prod γ).prod γ
  let W:=fun y:B=> -gradient J y.1
  let U₀:=spatial F-W
  have mt:=T.continuous.measurable
  let :IsProbabilityMeasure P₀:=law ▸ (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).2 inferInstance
  have oldM:HasMoment B₀:=prod_hasMoment (prod_hasMoment hm std_hasMoment) std_hasMoment
  have pM:HasMoment P₀:=law ▸ map_lipschitz T.lipschitzWith oldM
  have reg:=V0903ClockLowerPosition.actual μ hm f lf df pf h4 η i mass (gain p) (noiseSD ((rho η)⁻¹^2) 0 p)
    F cF pF J (dj.differentiable (by norm_num)) lj hK r bd law
  have me:Measurable (spatial F):=(toDual ℝ X).symm.continuous.measurable.comp
    (((compL ℝ X B ℝ).flip (inl ℝ X Q)).continuous.measurable.comp (measurable_fderiv ℝ _))
  have mw:Measurable U₀:=me.sub (lj.continuous.comp continuous_fst).neg.measurable
  have ui:MemLp U₀ 2 P₀:=by
    rw [←law]
    apply (memLp_map_measure_iff mw.aestronglyMeasurable mt.aemeasurable).2
    apply (OUProjection.memLp_condExp mt.comap_le reg.1).ae_eq
    filter_upwards [reg.2] with y hy
    change _=spatial F (T y)-(-gradient J (T y).1)
    rw [sub_neg_eq_add];exact hy
  have est:=normalized J dj cv iz ha lj F R₀ cF pF cR pR tR H pH fac g q cq pq tq
    (inferInstance:IsProbabilityMeasure P₀) pM prior sheared sRef dom fin ui
  have lower:=V0903ClockLowerPosition.energy μ hm f lf df pf h4 η i mass hp F cF pF J
    (dj.differentiable (by norm_num)) lj hK r bd law
  rw [law] at lower
  apply est.trans
  simpa only [U₀,W,Pi.sub_apply,sub_neg_eq_add] using add_le_add (mul_le_mul_right lower 2) le_rfl

theorem at_precision (μ:Measure S)[IsProbabilityMeasure μ](hm:HasMoment μ)(f:S→ℝ)
    (lf:μ=densityLaw (vol d (m+1)) f)(df:ContDiff ℝ 2 f)(pf:∀z,0<f z)
    (h4:VisitPostChartFourthTransport.fourth μ f≠⊤)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p)
    (J:X→ℝ)(dj:ContDiff ℝ 2 J)(cv:ConvexOn ℝ Set.univ J)
    (iz:Integrable (fun y=>exp (-J y)) volume){a:NNReal}(ha:0<a)(lj:LipschitzWith a (gradient J))
    (F R₀:B→ℝ)(cF:ContDiff ℝ 2 F)(pF:∀w,0<F w)(cR:ContDiff ℝ 2 R₀)(pR:∀w,0<R₀ w)
    (tR:TameRatio R₀ 1)(H:Q→ℝ)(pH:∀z,0<H z)(fac:∀y z,R₀ (y,z)=H z*exp (-J y))
    {K:ℝ}(hK:0≤K)(r:ℕ)(bd:∀w,‖fderiv ℝ (log ∘ F) w‖≤K*(1+‖w‖)^r)
    (g q:Q→ℝ)(cq:ContDiff ℝ 2 q)(pq:∀w,0<q w)(tq:TameRatio q 1)
    (k:Joint X→ℝ)(ck:ContDiff ℝ 2 k)(pk:∀z,0<k z)
    (C:S≃S)(cc:ContDiff ℝ 3 C)(ci:ContDiff ℝ 3 C.symm)
    (sp:∀y,peek (Fin.last m) (C y)=peek (Fin.last m) y)
    (tr:∀y w,C (y+atom (Fin.last m) w)=C y+atom (Fin.last m) w):
    let v₀:=(volume:Measure X).prod ((volume:Measure X).prod volume)
    let v₁:=(volume:Measure X).prod (volume:Measure X)
    let P₀:=densityLaw v₀ F
    let R:=densityLaw v₀ R₀
    let Pₓ:=densityLaw v₁ g
    let Rₓ:=densityLaw v₁ q
    let T:=kept (d:=d) (ncol η i) (act η) (gain p) (noiseSD ((rho η)⁻¹^2) 0 p)
    let A₀:=V0903ClockShearScoreRegression.retain (E:=X) (O:=X) (1/2)
    let z:=spareCompletion η
    let b:=observedColumn z (Fin.last m) (precisionGain (p+2))
    let gβ:=obs C (raw k b)
    let ν:=densityLaw (vol d (m+1)) gβ
    let O:=hi (fun y:S=>y.1) (fun y j=>peek j.castSucc y) (peek (Fin.last m)) η (p+2)
    let aβ:=fun y:S=>U (gβ ∘ unpack) J (pack y)
    let eβ:=V0903QuantitativeArray.E gβ J k (p+2) b C
    ((μ.prod γ).prod γ).map T=P₀ → R=(gibbs J).prod ((γ).prod γ) → P₀.map A₀=Pₓ → R.map A₀=Rₓ →
    V0903TimeScoreCoordinates.Domain («X»:=X) v₁ g q → klDiv P₀ R≠⊤ → (μ.prod γ).map O=ν.map pack →
    (∫⁻x,ENNReal.ofReal (‖V0903TimeScoreCoordinates.mark (logRatio g q) (inl ℝ X X) x‖^2) ∂Pₓ)≤
      2*(∫⁻y,ENNReal.ofReal (‖aβ y‖^2+‖eβ y‖^2) ∂ν)+
      ENNReal.ofReal (4*((a:ℝ)*(1/2))^2)*ENNReal.ofReal ((klDiv P₀ R).toReal-(klDiv Pₓ Rₓ).toReal):=by
  intro v₀ v₁ P₀ R Pₓ Rₓ T A₀ z b gβ ν O aβ eβ law prior sheared sRef dom fin high
  have est:=observed μ hm f lf df pf h4 η i mass hp J dj cv iz ha lj F R₀ cF pF cR pR tR H pH fac hK r bd g q cq pq tq law prior sheared sRef dom fin
  have upper:=V0903QuantitativeSecondPrice.position μ hm f df pf lf h4 J dj lj η i mass
    (by linarith : 10≤p+2) k ck pk C cc ci sp tr high
  exact est.trans (add_le_add (mul_le_mul_right upper 2) le_rfl)

end
end ColdStartV13.V0903ClockShearPaid
#assert_standard_axioms ColdStartV13.V0903ClockShearPaid.at_precision

#assert_standard_axioms ColdStartV13.V0903ClockShearPaid.observed

#assert_standard_axioms ColdStartV13.V0903ClockShearPaid.normalized
