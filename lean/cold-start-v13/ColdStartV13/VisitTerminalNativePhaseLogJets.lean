import ColdStartV13.VisitTerminalHeatMomentRatio
import ColdStartV13.VisitObservedPhaseDensityEnvelope
namespace ColdStartV13.VisitTerminalNativePhaseLogJets
open Real Set MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitObservedPhaseDensityEnvelope ColdStartV13.VisitJointPhaseDensityEnvelope
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitStackFiniteJetEnvelope ColdStartV13.VisitStackPolynomialLogTransport
open ColdStartV13.VisitStackBoundedJetLinear ColdStartV13.VisitTerminalHeatMomentRatio
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 900000
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
/-- Ordinary finite-Hilbert heat, preserving its actual volume normalization, not a
coordinatewise heat proxy for the arbitrary incoming joint phase. -/
theorem hilbert (μ:Measure E)[IsProbabilityMeasure μ](n:ℕ):
    ContDiff ℝ ω (fun x=>log (density μ 1 x)) ∧ PolyJets (fun x=>log (density μ 1 x)) n (n+1):=by
  classical
  let d:=Module.finrank ℝ E
  let V:=EuclideanSpace ℝ (Fin d)
  let e:E≃ₗᵢ[ℝ]V:=(stdOrthonormalBasis ℝ E).repr
  let ν:=μ.map e
  let : IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).2 inferInstance
  have hz(y:E):density μ 1 y=density ν 1 (e y):=by
    unfold density normalizer
    rw [show prefactor E 1=prefactor V 1 by unfold prefactor;rw [e.toLinearEquiv.finrank_eq]]
    congr 1
    rw [show ν=μ.map e from rfl,integral_map e.continuous.measurable.aemeasurable (show AEStronglyMeasurable (weight 1 (e y)) (μ.map e) by unfold weight;fun_prop)]
    apply integral_congr_ae (ae_of_all _ fun x=>?_);unfold weight
    rw [←map_sub,e.norm_map]
  let G:V→ℝ:=fun x=>log (density ν 1 x)
  have eq:(fun x=>log (density μ 1 x))=G ∘ e:=funext (fun x=>congrArg log (hz x))
  obtain ⟨ha,B,hB,hK⟩:=logdensity ν n
  rw [eq]
  refine ⟨ha.comp e.contDiff,⟨B,hB,?_⟩⟩
  intro j hj hjn y
  rw [e.norm_iteratedFDeriv_comp_right G]
  simpa only [e.norm_map] using hK j hj hjn (e y)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Arbitrary ACTUAL refreshed comparison law, all finite steps. The measure here
is precisely the old tagged phase used by the true terminal read, not the target law.
One density version and one joint law work for all tensor orders. -/
theorem actual {rows d:ℕ}{q L:ℝ}(F:Frame rows q L (Space d))(depth:ℕ){ξ:ℝ}(hξ:0<ξ)
    (history:ℕ→ℝ×ℝ)(j:ℕ):
    let μ:=phaseLaw F depth ξ history (j+1)
    ∃f:Joint (Space d)→ℝ, μ.map (WithLp.toLp 2)=densityLaw volume f ∧ (∀y,0<f y) ∧
      ContDiff ℝ ω (fun x=>log (f x)) ∧ ∀n,PolyJets (fun x=>log (f x)) n (n+1):=by
  intro μ
  let b:=length (history j).1 (history j).2
  let η:=sqrt (1-(1:ℝ)^2/(1+ξ))
  let W:=observationWhiteEquiv (E:=Space d) (length_pos (history j).1 (history j).2)
    (physical_observation_variance hξ (β:=1) zero_le_one le_rfl).1
  let prior:=beforeNoiseLaw (phaseLaw F depth ξ history j) (baseLaw rows (depth+1) d) b (frozenImpulse F depth (history j).1 (history j).2)
  let ρ:=prior.map (latentWhite b ξ 1 η)
  let : IsProbabilityMeasure μ:=(phaseLaw_hasMoment F depth ξ history (j+1)).1
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j):=(phaseLaw_hasMoment F depth ξ history j).1
  obtain ⟨_,hF⟩:=frozenImpulse_lipschitz F depth (history j).1 (history j).2
  let : IsProbabilityMeasure prior:=beforeNoiseLaw_probability _ _ b hF
  have hm:Measurable (latentWhite (E:=Space d) b ξ 1 η):=(WithLp.measurable_toLp _ _).comp (by fun_prop)
  let : IsProbabilityMeasure ρ:=(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let f:=fun y=>abs W.toContinuousLinearMap.det * density ρ 1 (W y)
  let g:=fun x=>log (density ρ 1 x)
  let c:=log |W.toContinuousLinearMap.det|
  obtain ⟨H,_,hp,_⟩:=actual_observed_phase_density_envelope F depth hξ history j (β:=1) zero_le_one le_rfl
  have h1:momentumObservedLaw μ 1 (sqrt (1-(1:ℝ)^2))=μ:=by
    rw [show sqrt (1-(1:ℝ)^2)=0 by norm_num,momentumObservedLaw]
    have e:observeMomentum (E:=Space d) 1 0=Prod.fst:=by funext z;simp [observeMomentum]
    rw [e,measurePreserving_fst.map_eq]
  have hdet:W.toContinuousLinearMap.det≠0:=by
    change LinearMap.det W.toLinearEquiv.toLinearMap≠0
    have h:(↑W.toLinearEquiv.det:ℝ)≠0:=W.toLinearEquiv.det.ne_zero
    simpa only [LinearEquiv.coe_det] using h
  have eq:(fun x=>log (f x))=(g ∘ W.toContinuousLinearMap)-(fun _=>-c):=by
    funext x;change log (abs W.toContinuousLinearMap.det * density ρ 1 (W x))=g (W x)- -c
    rw [Real.log_mul (abs_ne_zero.mpr hdet) ((gaussian_density_contDiff_pos ρ zero_lt_one).2 _).ne',sub_neg_eq_add,add_comm]
  have hg:ContDiff ℝ ω (g ∘ W.toContinuousLinearMap):=(hilbert ρ 0).1.comp W.toContinuousLinearMap.contDiff
  refine ⟨f,h1 ▸ H,hp,?_,?_⟩
  · rw [eq];exact hg.sub contDiff_const
  · intro n
    obtain ⟨B,hB,hK⟩:=poly_comp g W.toContinuousLinearMap (hilbert ρ n).1 W.toContinuousLinearMap.contDiff (hilbert ρ n).2
      (linear W.toContinuousLinearMap n) W.toContinuousLinearMap.lipschitzWith
    refine ⟨B,hB,?_⟩
    intro k hk hkn y
    rw [eq,positive_sub_const _ hg _ (by omega : 0<k)]
    exact hK k hk hkn y
end
end ColdStartV13.VisitTerminalNativePhaseLogJets
#print axioms ColdStartV13.VisitTerminalNativePhaseLogJets.hilbert
#print axioms ColdStartV13.VisitTerminalNativePhaseLogJets.actual
