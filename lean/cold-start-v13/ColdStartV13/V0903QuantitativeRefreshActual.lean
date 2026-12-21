import ColdStartV13.V0903QuantitativeRefresh
import ColdStartV13.VisitTerminalScheduledSourceEntropy
import ColdStartV13.V0903QuantitativeStaticPreNoise
import ColdStartV13.V0903QuantitativeRefreshFiniteRead

/-! For all positive original histories the pre-refresh integrability
premise of the averaged OU tariff follows from the true original
incoming phase entropy and the exact pre-noise entropy compactor. -/
namespace ColdStartV13.V0903QuantitativeRefreshActual
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning (Space)
open ClockScheduledHstarPrice (Data)
open KineticLengthHistoryLaw RandomLengthDisintegration V0903QuantitativeRefreshLengths
open KineticActualHistoryAveraging ComparisonEntropySchedule KineticUnitReference
open ScheduledComparisonLaw (phaseLaw)
open ModerateInitializationEntropy GibbsCurvature HeatTail

open ComparisonEndpointKernels (preNoiseKernel)
open HeatEndpoint
open V0903QuantitativeRefresh (before after)
open scoped ENNReal
noncomputable section

private abbrev ref {d:ℕ} (D:Data d) := gibbs (scaledPotential D.U D.a)

private theorem prior_probability {d : ℕ} [Nontrivial (Space d)] (C : Data d) : IsProbabilityMeasure (ref C) :=
  gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))

theorem finite_of_paid {A:Type*}[MeasurableSpace A](μ:Measure A)(g:A→ℝ≥0∞)
    (ae:∀ᵐx ∂μ,g x<⊤)(hi:Integrable (fun x=>(g x).toReal) μ):(∫⁻x,g x ∂μ)≠⊤:=by
  have zz:(∫⁻x,g x ∂μ)=ENNReal.ofReal (∫x,(g x).toReal ∂μ):=by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (ae.mono (fun x hx=>(ENNReal.ofReal_toReal hx.ne).symm))
  rw [zz];exact ENNReal.ofReal_ne_top

theorem finite {d:ℕ}[Nontrivial (Space d)](D:Data d)(hist:ℕ→ℝ×ℝ)(step:ℕ):
    let _ : IsProbabilityMeasure (ref D):=prior_probability D
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let a:=fun s:ℝ=>(pastLengths (step+1) hist,s)
    let A:=fun s=>preNoiseEntropy D.frame h ξ (ref D) (step+1) (a s)
    (∫⁻s,A s ∂lengthScalarLaw)≠⊤:=by
  intro hπ h ξ a A
  let : IsProbabilityMeasure (ref D) := hπ
  have hh:h≤D.k:=(Nat.sub_le _ _).trans (show D.H≤D.k from Nat.div_le_self _ _)
  have hξ:0<ξ:=mul_pos (by norm_num) (Real.sqrt_pos.2 (Precision.m_pos ((by decide : 1≤16).trans D.k16)
    (zero_le_one.trans D.hk)))
  have hold:= (VisitTerminalScheduledSourceEntropy.actual D.frame h hξ hist step (ref D)).1
  have f:=V0903QuantitativeStaticPreNoise.sampled D hh ξ hist step 0 step (ref D) hold
  change (∫⁻s,preNoiseEntropy D.frame h ξ (ref D) (step+1) (pastLengths (step+1) hist,s) ∂lengthScalarLaw)≠⊤
  rw [V0903QuantitativeRefreshFiniteRead.same D.frame h ξ (ref D) (step+1) (pastLengths (step+1) hist) step]
  exact f


theorem actual {d:ℕ}[Nontrivial (Space d)](D:Data d)(hist:ℕ→ℝ×ℝ)(step:ℕ):
    let _ : IsProbabilityMeasure (ref D):=prior_probability D
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let a:=fun s:ℝ=>(pastLengths (step+1) hist,s)
    let k:=fun s=>appendScalar (step+1) (a s)
    let H:=fun s=>sourcePhaseEntropy D.frame h ξ (step+2) (gibbs (J (scaledPotential D.U D.a))) (k s)
    let A:=fun s=>preNoiseEntropy D.frame h ξ (ref D) (step+1) (a s)
    let G:=(∫s,(A s).toReal ∂lengthScalarLaw)-(∫s,(H s).toReal ∂lengthScalarLaw)
    (∫⁻s,ENNReal.ofReal |after D h ξ (step+2) (k s)-before D h ξ (step+1) (a s)| ∂lengthScalarLaw)
      ≤ENNReal.ofReal (V0106BracketTariff.cost*(1+(D.L:ℝ))^4*G):=by
  intro hπ h ξ a k H A G
  let : IsProbabilityMeasure (ref D) := hπ
  exact V0903QuantitativeRefresh.averaged D h hist (step+1) (finite D hist step)


theorem heat_nonnegative {d:ℕ}[Nontrivial (Space d)](D:Data d)(hist:ℕ→ℝ×ℝ)(step:ℕ):
    let _ : IsProbabilityMeasure (ref D):=prior_probability D
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let a:=fun s:ℝ=>(pastLengths (step+1) hist,s)
    let k:=fun s=>appendScalar (step+1) (a s)
    let H:=fun s=>sourcePhaseEntropy D.frame h ξ (step+2) (gibbs (J (scaledPotential D.U D.a))) (k s)
    let A:=fun s=>preNoiseEntropy D.frame h ξ (ref D) (step+1) (a s)
    let G:=(∫s,(A s).toReal ∂lengthScalarLaw)-(∫s,(H s).toReal ∂lengthScalarLaw)
    0≤G:=by
  intro hπ h ξ a k H A G
  let : IsProbabilityMeasure (ref D) := hπ
  let c:=V0106BracketTariff.cost*(1+(D.L:ℝ))^4
  have hc:0<c:=mul_pos V0106BracketTariff.cost_pos (by positivity)
  have ma:Measurable A:=(preNoiseEntropy_measurable D.frame h ξ (ref D) (step+1)).comp
    (measurable_const.prodMk measurable_id)
  have fin: (∫⁻s,A s ∂lengthScalarLaw)≠⊤:=finite D hist step
  have ia:=integrable_toReal_of_lintegral_ne_top ma.aemeasurable fin
  have hpoint : ∀ᵐs ∂lengthScalarLaw,(H s).toReal≤(A s).toReal := by
    filter_upwards [fresh_scalar_supported,ae_lt_top ma fin] with s hs hf
    have paid:=V0903QuantitativeRefresh.retained D h hist (step+1) hs hf.ne
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans paid) hc)
  have iw : Integrable (fun x=>Real.exp (-scaledPotential D.U D.a x)) volume :=
    scaled_integrable D.pars.1 (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le D.hk)) D.hsc
      D.hU.continuous D.x₀ D.hmode)
  let : IsProbabilityMeasure (gibbs (J (scaledPotential D.U D.a))) :=
    (heat_potential_density iw).2.2 ▸ HeatEndpoint.isProbabilityMeasure_heatLaw (ref D) 1
  have mk:Measurable k:=(appendScalar_measurePreserving (step+1)).measurable.comp
    (measurable_const.prodMk measurable_id)
  have mh:Measurable H:=(sourcePhaseEntropy_measurable D.frame h ξ (step+2) (gibbs (J (scaledPotential D.U D.a)))).comp mk
  have ih:Integrable (fun s=>(H s).toReal) lengthScalarLaw:=ia.mono' mh.ennreal_toReal.aestronglyMeasurable
    (hpoint.mono (fun s hs=>by simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg] using hs))
  exact sub_nonneg.mpr (integral_mono_ae ih ia hpoint)

end
end ColdStartV13.V0903QuantitativeRefreshActual
#assert_standard_axioms ColdStartV13.V0903QuantitativeRefreshActual.finite_of_paid
#assert_standard_axioms ColdStartV13.V0903QuantitativeRefreshActual.actual

#assert_standard_axioms ColdStartV13.V0903QuantitativeRefreshActual.finite
#assert_standard_axioms ColdStartV13.V0903QuantitativeRefreshActual.heat_nonnegative
