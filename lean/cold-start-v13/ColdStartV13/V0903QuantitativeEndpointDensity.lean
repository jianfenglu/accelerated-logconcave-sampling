import ColdStartV13.V0903QuantitativeEndpointJet
import ColdStartV13.V0808SharpPositionDensity
import ColdStartV13.V0106RefreshScoresCore
import ColdStartV13.V0903TimeScoreCoordinates
import ColdStartV13.HeatEquation

/-! Signed H-space scores of the actual physical endpoint. In the momentum
fibre the true joint Haar density divided by the standard normal factors is
proportional to the canonical retained likelihood. The proportionality
constant is never differentiated in the retained x variable. -/
namespace ColdStartV13.V0903QuantitativeEndpointDensity
open MeasureTheory ProbabilityTheory Real Set InnerProductSpace ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSparePhysical (precisionGain)
open VisitActualPhaseMomentumL2 (actual_observed_cond fibre fibre_eq)
open V0808RetainedFisherRealization (mark)
open VisitEdropInitialConditionalMarks (sourceZ)
open VisitFullMomentumHeatScore (normalizedMomentumScore)
open RetainedWarmLikelihood
open ParametricRetainedLikelihood (parametric_ell_measurable)
open ComparisonMomentStep (noisyPhase noisyPhase_probability)
open V0106RefreshScores (observed physical)
open V0903QuantitativeEndpointJet (ratio)
open VisitComplementDensity (pairDensity stdDensity stdDensity_contDiff stdDensity_pos stdGaussian_eq_densityLaw)
open RelativeDeBruijn (densityLaw logRatio)
open private std_open from ColdStartV13.VisitActualPhaseMomentumL2
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open private potential_eq_donor density_eq_exp_potential from ColdStartV13.HeatEquation
open scoped ENNReal Gradient RealInnerProductSpace ProbabilityTheory
noncomputable section
variable {d:ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "γ" => stdGaussian X
local notation "VV" => Measure.prod (volume:Measure X) (volume:Measure X)

/-- Reweight the original two-dimensional Haar density by both of the
actual standard normal densities before comparing conditional versions. -/
theorem divided (a:S→ℝ)(da:Differentiable ℝ a):
    densityLaw ((γ).prod γ) (ratio a)=densityLaw (VV) a:=by
  let D:=fun x:X=>ENNReal.ofReal (stdDensity x)
  let G:=fun z:S=>D z.1*D z.2
  let K:=fun z:S=>ENNReal.ofReal (ratio a z)
  have md:Measurable D:=stdDensity_contDiff.continuous.measurable.ennreal_ofReal
  have mg:Measurable G:=(md.comp measurable_fst).mul (md.comp measurable_snd)
  have mk:Measurable K:=(V0903QuantitativeEndpointJet.differentiable a da).continuous.measurable.ennreal_ofReal
  have eg:γ=(volume:Measure X).withDensity D:=stdGaussian_eq_densityLaw
  unfold densityLaw
  rw [eg,prod_withDensity md md]
  change ((VV).withDensity G).withDensity K=_
  rw [←withDensity_mul _ mg mk]
  congr 1
  funext z
  change (ENNReal.ofReal (stdDensity z.1)*ENNReal.ofReal (stdDensity z.2))*ENNReal.ofReal (ratio a z)=_
  rw [←ENNReal.ofReal_mul (stdDensity_pos _).le,←ENNReal.ofReal_mul (mul_pos (stdDensity_pos _) (stdDensity_pos _)).le]
  unfold ratio
  congr 1
  field_simp [(stdDensity_pos z.1).ne',(stdDensity_pos z.2).ne']

theorem momentum (Λ:Measure S)[IsProbabilityMeasure Λ]{p:ℝ}(hp:10≤p)
    (a:S→ℝ)(da:Differentiable ℝ a)(pa:∀z,0<a z)
    (law:observed Λ (precisionGain p)=densityLaw (VV) a):
    let β:=precisionGain p
    ∀ᵐ z ∂observed Λ β, sourceZ Λ p z=
      β⁻¹ • (toDual ℝ X).symm (fderiv ℝ (fun y=>log (ratio a (z.1,y))) z.2):=by
  intro β
  let f:=ratio a
  let g:=fun z:S=>exp (ell (Λ.condKernel z.1) β z.2)
  let K:=fibre Λ.condKernel β
  let M:=observed Λ β
  let : (γ).IsOpenPosMeasure:=std_open
  have data:=precisionGain_bounds hp
  have hβ:0<β:=data.1
  have hb:β≤1:=(sq_le_sq₀ hβ.le zero_le_one).mp (by simpa only [one_pow] using data.2.2)
  have hlt:β^2<1:=by
    dsimp [β,precisionGain]
    rw [sq_sqrt (by positivity)]
    exact (div_lt_one₀ (by linarith)).2 (by linarith)
  have lawK:M=Λ.fst ⊗ₘ K:=actual_observed_cond Λ hβ hb
  have eq:Λ.fst ⊗ₘ K=densityLaw ((γ).prod γ) f:=lawK.symm.trans (law.trans (divided a da).symm)
  have cF:Continuous f:=(V0903QuantitativeEndpointJet.differentiable a da).continuous
  have mg:Measurable g:=(parametric_ell_measurable Λ.condKernel (measurable_const (a:=β))).exp
  have ek(x:X):K x=(γ).withDensity (fun y=>ENNReal.ofReal (g (x,y))):=by
    rw [show K x=RetainedWarmLikelihood.retainedLaw (Λ.condKernel x) β from fibre_eq Λ.condKernel hβ hb x,
      retainedLaw_eq_tilted_reference_density _ hlt]
  have good:=VisitPositiveFibreScoreUniqueness.proportional γ Λ.fst γ K f g cF.measurable mg
    (fun x=>cF.comp (continuous_const.prodMk continuous_id))
    (fun x=>continuous_exp.comp (ell_contDiff (Λ.condKernel x) hlt).continuous)
    (V0903QuantitativeEndpointJet.positive a pa) (fun z=>exp_pos _) ek eq
  have ef:M.map Prod.fst=Λ.fst:=by rw [lawK,←Measure.fst,Measure.fst_compProd]
  rw [←ef] at good
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable good] with z hz
  obtain ⟨c,hc,eqc⟩:=hz
  have leg:log ∘ (fun y=>g (z.1,y))=ell (Λ.condKernel z.1) β:=funext (fun y=>log_exp _)
  have der:=VisitPositiveFibreScoreUniqueness.log_derivative (fun y=>f (z.1,y)) (fun y=>g (z.1,y))
    (fun _=>exp_pos _) hc eqc z.2 (by rw [leg];exact (ell_contDiff (Λ.condKernel z.1) hlt).differentiable (by norm_num) _)
  rw [leg] at der
  change (toDual ℝ X).symm (β⁻¹ • fderiv ℝ (ell (Λ.condKernel z.1) β) z.2)=_
  rw [map_smul,←der]
  rfl

theorem actual (Q:Measure S)[IsProbabilityMeasure Q]{b:ℝ}(hb:0<b){p:ℝ}(hp:10≤p)
    (a:S→ℝ)(da:Differentiable ℝ a)(pa:∀z,0<a z)
    (V:X→ℝ)(dv:Differentiable ℝ V)(r:X→ℝ)(rv:∀x,r x=exp (-V x)):
    let Λ:=noisyPhase Q b 0
    let : IsProbabilityMeasure Λ:=noisyPhase_probability Q b 0
    let β:=precisionGain p
    let M:=observed Λ β
    let L:=logRatio a (pairDensity (E:=X) r)
    let u:=V0903TimeScoreCoordinates.mark L (inl ℝ X X)
    let w:=V0903TimeScoreCoordinates.mark L (inr ℝ X X)
    M=densityLaw (VV) a →
    (u=ᵐ[M] mark Q b 0 p V) ∧
      (fun z=>β⁻¹ • w z)=ᵐ[M] sourceZ Λ p ∧
      physical Q b 0 p V=β⁻¹*(∫z,inner ℝ (u z) (w z) ∂M):=by
  intro Λ _ β M L u w law
  have us:=V0808SharpPositionDensity.identifies Q hb 0 (by linarith : 0<p) V a da pa law
  have ds(z:S)(q:X):=V0903QuantitativeEndpointJet.actual a da pa V dv r rv z q
  have eu:u=ᵐ[M] mark Q b 0 p V:=by
    filter_upwards [us] with z hz
    rw [←hz]
    apply ext_inner_right ℝ
    intro q
    rw [show inner ℝ (u z) q=fderiv ℝ L z (q,0) from V0903TimeScoreCoordinates.mark_apply _ _ _ _,
      (ds z q).1,V0808SharpPositionDensity.position,inner_add_left,toDual_symm_apply,inner_gradient_left]
    rfl
  have ew:(fun z=>β⁻¹ • w z)=ᵐ[M] sourceZ Λ p:=by
    filter_upwards [momentum Λ hp a da pa law] with z hz
    rw [hz]
    apply congrArg (β⁻¹ • ·)
    apply ext_inner_right ℝ
    intro q
    rw [show inner ℝ (w z) q=fderiv ℝ L z (0,q) from V0903TimeScoreCoordinates.mark_apply _ _ _ _,
      (ds z q).2,toDual_symm_apply]
  refine ⟨eu,ew,?_⟩
  change (∫z,inner ℝ (mark Q b 0 p V z) (sourceZ Λ p z) ∂M)=_
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [eu,ew] with z h1 h2
  rw [←h1,←h2,real_inner_smul_right]

/-- The manuscript reference has no unspecified position normalization:
its heat density is literally exp(−V). -/
theorem heat (prior:Measure X)[IsProbabilityMeasure prior] :
    ∀x,HeatEquation.density prior 1 x=exp (-GaussianConvolution.smoothedPotential prior 1 x):=by
  intro x
  have e:GaussianConvolution.smoothedPotential prior 1=HeatEquation.potential prior ((1:ℝ)^2):=by
    rw [potential_eq_donor];rfl
  rw [e,one_pow]
  exact congrFun (density_eq_exp_potential prior (by norm_num : 0<(1:ℝ))) x
end
end ColdStartV13.V0903QuantitativeEndpointDensity
#assert_standard_axioms ColdStartV13.V0903QuantitativeEndpointDensity.actual
#assert_standard_axioms ColdStartV13.V0903QuantitativeEndpointDensity.heat
