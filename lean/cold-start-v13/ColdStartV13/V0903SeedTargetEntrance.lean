import ColdStartV13.V0106SeedCoercivity
import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.ScheduledInitialCoordinates
import ColdStartV13.VisitSharpSeed
import ColdStartV13.VisitImpulseSourceEntropy
import ColdStartV13.KineticActualHistoryAveragingCore
import ColdStartV13.StandardAxiomAudit

/-! On the actual scheduled Gibbs/heat target, price initial phase
entropy by 12 L times the actual initial canonical Fisher. -/
namespace ColdStartV13.V0903SeedTargetEntrance
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open GibbsCurvature HeatTail ModerateInitializationEntropy ModerateInitializationMoments ModerateInitializationBudget
open KineticSeedScoreIdentity KineticActualHistoryAveraging KineticCanonicalFisherHistory
open RandomLengthDisintegration PhysicalLengthReplay
open scoped ENNReal NNReal
noncomputable section

theorem actual {d:ℕ}(C:Data d)(h0:C.U 0=0)(hm:∀x,C.U 0≤C.U x)
    (n:ℕ)(ξ:ℝ)(k:Fin 0→ℝ):
    let W:=scaledPotential C.U C.a
    let V:=J W
    let I:=canonicalFisher C.frame n ξ V 0 k
    let R:=sourceRegularizer C.frame n ξ V (1/32) 0 k
    let ν:=heatLaw (gibbs W) 1
    let H:=klDiv (seedLaw d) (ν.prod (stdGaussian (Space d)))
    H≠⊤ ∧ H.toReal≤12*(C.L:ℝ)*I ∧ I=∫x,‖positionRelativeScore W x‖^2 ∂stdGaussian (Space d) ∧ I=131072*R :=by
  intro W V I R ν H
  let X:=Space d
  let a : NNReal:=⟨C.a,C.pars.1.le⟩
  have a₀:0<a:=by exact_mod_cast C.pars.1
  have hA:90≤C.A:=by have :=C.hA;omega
  have ha := (ScheduledInitialCoordinates.scheduled_root_residual_constants hA C.k16 (s:=C.s) rfl C.cut).2
  have hLip : LipschitzWith 1 (gradient C.U) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    change ‖(toDual ℝ X).symm (fderiv ℝ C.U x) - (toDual ℝ X).symm (fderiv ℝ C.U y)‖ ≤ _
    rw [← map_sub, (toDual ℝ X).symm.norm_map]
    exact C.hlip x y
  obtain ⟨hD,hsc,hmode,hg,_,_⟩ := scaled_initial_assumptions C.hU.differentiable_one a₀ C.hk C.hsc hLip h0 hm
  have hi : Integrable (fun x=>Real.exp (-W x)) volume := scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have hd : Module.finrank ℝ (Space d)=d:=finrank_euclideanSpace_fin
  have hκu : C.κ≤Precision.size (Module.finrank ℝ (Space d)) C.eps^C.cutoff:=by rw [hd];exact C.hku
  have hb := initial_budget_on_exact_schedule C.hU.differentiable_one C.hA C.hk hκu C.hsc hLip h0 hm
  simp only [hd] at hb
  have hread:I=∫x,‖positionRelativeScore W x‖^2 ∂stdGaussian X:=by
    change (HeatPosteriorUpper.gibbsFisher (ExactLMCMixing.quadratic 1) V (stdGaussian X)).toReal=_
    rw [gibbsFisher_seed_score W hi]
    exact (integral_fun_fst (μ:=stdGaussian X) (ν:=stdGaussian X) (fun x=>‖positionRelativeScore W x‖^2)).trans
      (by simp only [probReal_univ,one_smul])
  have hdI : (d:ℝ)≤4*I:=by
    rw [hread]
    have base := V0106SeedCoercivity.actual (E:=X) (F:=W) (a:=a) hD ha
      (div_pos C.pars.1 (zero_lt_one.trans_le C.hk)) hsc hmode hg
    have rankEq : (Module.finrank ℝ X:ℝ)=(d:ℝ) := by exact_mod_cast hd
    rw [rankEq] at base
    set_option pp.all true in exact base
  have pre:H.toReal≤3*(d:ℝ)*(C.L:ℝ):=hb.2.2.1
  have dL:=mul_le_mul_of_nonneg_right hdI (show 0≤(C.L:ℝ) from by positivity)
  have eq : sourceMomentumEntropy C.frame n ξ 0 (gibbs V) k=0:=by
    let μ:=gibbs V
    let : IsProbabilityMeasure μ:=by
      rw [show μ=ν from (heat_potential_density hi).2.2.symm]
      let : IsProbabilityMeasure (gibbs W):=gibbs_probability hi
      exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
    unfold sourceMomentumEntropy sourcePhaseEntropy sourcePositionEntropy
    rw [VisitSharpSeed.zero_phase,Measure.fst_prod,VisitImpulseSourceEntropy.prod_same,sub_self]
  refine ⟨hb.2.1,by linarith only [pre,dL],hread,?_⟩
  change I=131072*((1/32:ℝ)^2/128*I+ξ*sourceMomentumEntropy C.frame n ξ 0 (gibbs V) k)
  rw [eq];ring

end
end ColdStartV13.V0903SeedTargetEntrance
#assert_standard_axioms ColdStartV13.V0903SeedTargetEntrance.actual
#print axioms ColdStartV13.V0903SeedTargetEntrance.actual
