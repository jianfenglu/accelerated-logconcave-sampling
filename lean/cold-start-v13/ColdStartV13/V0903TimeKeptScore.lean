import ColdStartV13.VisitObservedPhaseDensityEnvelope
import ColdStartV13.VisitActualScoreGrowth
import ColdStartV13.VisitTerminalBetaDensityVersion
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903TimeKeptScore
open MeasureTheory ProbabilityTheory Real ContinuousLinearEquiv InnerProductSpace WithLp
open HeatEquation (density gaussian_density_contDiff_pos)
open HeatTail (heatLaw heatLaw_eq_densityLaw)
open VisitJointPhaseWhite (Joint stdGaussian_product_toL2)
open VisitJointPhaseDensityPullback (map_continuous_linear_density map_density_pullback)
open VisitObservedPhaseDensityEnvelope (observationWhiteEquiv)
open RelativeDeBruijn (densityLaw)
noncomputable section
variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The doubly kept position and O₀ have two independent nonsingular noises.
After diagonal whitening their joint law is exactly time-one heat of their
actual common old mean. Consequently the normalized kept density has a C²
log and a linear absolute score even when the old phase has no spatial
smoothness. This uses neither a C¹ disintegration nor a posterior uniformity
hypothesis. -/
theorem actual (μ:Measure A) [IsProbabilityMeasure μ] (F G:A→E) (mF:Measurable F) (mG:Measurable G)
    {a b:ℝ} (pa:0<a) (pb:0<b) (p:E×E→ℝ) (cp:Continuous p) (pp:∀x,0<p x)
    (law : ((μ.prod (stdGaussian E)).prod (stdGaussian E)).map (fun z=>
      (F z.1.1+a • z.1.2,G z.1.1+b • z.2))=densityLaw ((volume : Measure E).prod volume) p) :
    ContDiff ℝ 2 (log ∘ p) ∧ ∃K≥0,∀x,‖fderiv ℝ (log ∘ p) x‖≤K*(1+‖x‖) := by
  let γ := stdGaussian E
  let m := (volume : Measure E).prod (volume : Measure E)
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
  let W := observationWhiteEquiv (E:=E) pa pb
  let C := L.trans W
  let H := fun z:A=>C (F z,G z)
  let ρ := μ.map H
  let M := ((μ.prod γ).prod γ).map (fun z=>(F z.1.1+a • z.1.2,G z.1.1+b • z.2))
  have mH : Measurable H := C.continuous.measurable.comp (mF.prodMk mG)
  have mz : Measurable (fun z:(A×E)×E=>(F z.1.1+a • z.1.2,G z.1.1+b • z.2)) := by fun_prop
  let e : (A×E)×E≃ᵐA×(E×E) := MeasurableEquiv.prodAssoc
  have hQ : ((μ.prod γ).prod γ).map e=μ.prod (γ.prod γ) := (measurePreserving_prodAssoc μ γ γ).map_eq
  have heat : M.map C=heatLaw ρ 1 := by
    unfold heatLaw
    rw [←stdGaussian_product_toL2 (E:=E),show ρ=μ.map H from rfl,
      Measure.map_prod_map μ (γ.prod γ) mH (WithLp.measurable_toLp 2 _),
      Measure.map_map (by fun_prop) (mH.prodMap (WithLp.measurable_toLp 2 _)),
      ←hQ,Measure.map_map ((by fun_prop : Measurable (fun z:Joint E×Joint E=>z.1+sqrt 1 • z.2)).comp
        (mH.prodMap (WithLp.measurable_toLp 2 _))) e.measurable]
    dsimp only [M]
    rw [Measure.map_map C.continuous.measurable mz]
    congr 1
    funext z
    apply WithLp.ofLp_injective 2
    change (a⁻¹ • (F z.1.1+a • z.1.2),b⁻¹ • (G z.1.1+b • z.2))=
      (a⁻¹ • F z.1.1+sqrt 1 • z.1.2,b⁻¹ • G z.1.1+sqrt 1 • z.2)
    simp [smul_add,smul_smul,pa.ne',pb.ne']
  have pD := gaussian_density_contDiff_pos ρ (show (0:ℝ)<1 by norm_num)
  let J := |W.toContinuousLinearMap.det|
  let q := fun x:E×E=>J*density ρ 1 (C x)
  have hJ : 0<J := by
    apply abs_pos.mpr
    change LinearMap.det W.toLinearEquiv.toLinearMap≠0
    simpa only [LinearEquiv.coe_det] using (W.toLinearEquiv.det).ne_zero
  have cqd : ContDiff ℝ 2 q := contDiff_const.mul ((pD.1.of_le (by norm_num)).comp C.contDiff)
  have pq (x) : 0<q x := mul_pos hJ (pD.2 _)
  have mL := L.continuous.measurable
  have wvol : m.map L=volume := (WithLp.volume_preserving_toLp E E).map_eq
  let pt := fun z:Joint E=>J*density ρ 1 (W z)
  have mt : Measurable pt := measurable_const.mul (pD.1.continuous.measurable.comp W.continuous.measurable)
  have pL : (densityLaw m q).map L=densityLaw volume pt := by
    have v := map_density_pullback m mL mt.ennreal_ofReal
    rw [wvol] at v
    exact v
  have hw := map_continuous_linear_density volume W (density ρ 1) pD.1.continuous (fun x=>(pD.2 x).le)
  have new : (densityLaw m q).map C=densityLaw volume (density ρ 1) := by
    change (densityLaw m q).map (W ∘ L)=_
    rw [←Measure.map_map W.continuous.measurable mL,pL]
    exact hw
  have hp := VisitTerminalBetaDensityVersion.same m p q cp cqd.continuous (fun x=>(pp x).le) (fun x=>(pq x).le)
    (MeasurableEquiv.map_measurableEquiv_injective C.toHomeomorph.toMeasurableEquiv (by
      change (densityLaw m p).map C=(densityLaw m q).map C
      rw [←law,new,←heatLaw_eq_densityLaw ρ (show (0:ℝ)<1 by norm_num)];exact heat))
  have cg := pD.1.log (fun x=>(pD.2 x).ne')
  obtain ⟨K,hK,kb⟩ := VisitActualScoreGrowth.gaussian_log_score_linear_growth ρ (a:=1) zero_lt_one (b:=1) le_rfl
  have ratio : log ∘ p=fun x=>log J+log (density ρ 1 (C x)) := by
    rw [hp];exact funext (fun x=>log_mul hJ.ne' (pD.2 _).ne')
  rw [ratio]
  refine ⟨contDiff_const.add (cg.comp C.contDiff),K*‖C.toContinuousLinearMap‖*(1+‖C.toContinuousLinearMap‖),by positivity,?_⟩
  intro x
  have derivx := (((cg.differentiable (by norm_num) (C x)).hasFDerivAt.comp x C.hasFDerivAt).const_add (log J)).fderiv
  simp only [Function.comp_apply] at derivx
  rw [derivx]
  have e := kb 1 ⟨le_rfl,le_rfl⟩ (C x)
  simp only [HeatNoiseScore.logDensityScore,LinearIsometryEquiv.norm_map] at e
  let w := ‖C.toContinuousLinearMap‖
  have hw₀:0≤w := by dsimp only [w];exact norm_nonneg C.toContinuousLinearMap
  have hxx : 1+‖C x‖≤1+w*‖x‖ := add_le_add (le_refl (1:ℝ)) (C.toContinuousLinearMap.le_opNorm x)
  have hxx' : 1+w*‖x‖≤(1+w)*(1+‖x‖) := by nlinarith [norm_nonneg x]
  calc
    _ ≤ ‖fderiv ℝ (fun y=>log (density ρ 1 y)) (C x)‖*w := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (K*((1+w)*(1+‖x‖)))*w :=
      mul_le_mul_of_nonneg_right (e.trans (mul_le_mul_of_nonneg_left (hxx.trans hxx') hK.le)) hw₀
    _ = _ := by dsimp only [w];ring
end
end ColdStartV13.V0903TimeKeptScore
#assert_standard_axioms ColdStartV13.V0903TimeKeptScore.actual
