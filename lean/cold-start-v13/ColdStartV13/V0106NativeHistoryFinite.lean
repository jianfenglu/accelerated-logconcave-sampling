import ColdStartV13.KineticActualFinitePhase
import ColdStartV13.KineticSourceClockSelectorCore
import ColdStartV13.KineticUnitReference
import ColdStartV13.V0106RetainedNativePreNoiseCost
import ColdStartV13.V0106PrefixReceiver
import ColdStartV13.StandardAxiomAudit

/-! Original old and pre-noise finiteness on the exact scheduled history law. -/
namespace ColdStartV13.V0106NativeSourceEntropy
open Set Filter MeasureTheory ProbabilityTheory InformationTheory Real
open VisitArrayConditioning ClockScheduledHstarPrice GibbsCurvature
open KineticActualFinitePhase KineticSourceClockSelector KineticUnitReference
open KineticLengthHistoryLaw KineticActualHistoryAveraging KineticSourceHistoryParam
open RandomLengthDisintegration ComparisonEntropySchedule
open VisitImpulseNativeRootAvLog ModerateInitializationEntropy
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open scoped ENNReal
noncomputable section
variable {d h : ℕ}

/-- The finiteness required by the signed clock estimate is automatic for
almost every noninitial retained history. A realizing raw history exists on
that same event, not just a realization from an unspecified coupling. -/
theorem ae_finite_realizing_history (C : Data d) (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) :
    ∀ᵐ k ∂pastLaw (j+1),
      sourcePhaseEntropy C.frame n ξ (j+1) (gibbs (J (scaledPotential C.U C.a))) k ≠ ⊤ ∧
      ∃ history : ℕ → ℝ×ℝ, pastLengths (j+1) history = k := by
  let W := scaledPotential C.U C.a
  have hW : Continuous W :=
    C.hU.continuous.comp (continuous_id.const_smul (√C.a))
  have hi : Integrable (fun x => exp (-W x)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode
      (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have hsc : StrongConvexOn univ (C.a*C.κ⁻¹) W :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn C.pars.1.le C.hsc
  obtain ⟨hV,hIV,_,hVL,_,_⟩ := actual_unit_reference hW hi
    (mul_pos C.pars.1 (inv_pos.mpr (zero_lt_one.trans_le C.hk))) hsc
  obtain ⟨b,_,hb⟩ := actual_output_phase_entropy_uniform C.frame n hξ j hV hVL hIV
  filter_upwards [hb,V0106PrefixReceiver.realizes_ae (j+1)] with k hfin hsup
  obtain ⟨hist,histEq⟩ := hsup
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin, hist, histEq⟩

/-- At almost every noninitial history the exact pre-noise scalar KL is
integrable as a real function *and* finite in extended integral. In particular
no infinite KL is silently made zero by taking its real part. -/
theorem preNoise_finite_on_history (C : Data d) (hH : h+1=C.H) (hh : h≤C.k)
    {ξ : ℝ} (hξ : 0<ξ) (j : ℕ) :
    letI : IsProbabilityMeasure (ref C) := prior_probability C
    ∀ᵐ k ∂pastLaw (j+1), (∫⁻ s, preNoiseEntropy C.frame h ξ (ref C) (j+1) (k,s)
      ∂lengthScalarLaw) ≠ ⊤ := by
  let : IsProbabilityMeasure (ref C) := prior_probability C
  filter_upwards [ae_finite_realizing_history C h hξ j] with k hk
  obtain ⟨hfin,history,rfl⟩ := hk
  have hCost := retained_native_preNoise_cost C hH hh ξ history j 0 0 hfin
  let f := fun s => preNoiseEntropy C.frame h ξ (ref C) (j+1) (pastLengths (j+1) history,s)
  have hf : Measurable f := (preNoiseEntropy_measurable C.frame h ξ (ref C) (j+1)).comp
    (measurable_const.prodMk measurable_id)
  have he : (fun s => ENNReal.ofReal (f s).toReal) =ᵐ[lengthScalarLaw] f :=
    hCost.1.mono fun _ hx => ENNReal.ofReal_toReal hx.ne
  change (∫⁻ s, f s ∂lengthScalarLaw) ≠ ⊤
  rw [← lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal hCost.2.1
    (ae_of_all _ (fun _ => ENNReal.toReal_nonneg))]
  exact ENNReal.ofReal_ne_top

end
end ColdStartV13.V0106NativeSourceEntropy
#assert_standard_axioms ColdStartV13.V0106NativeSourceEntropy.ae_finite_realizing_history
#assert_standard_axioms ColdStartV13.V0106NativeSourceEntropy.preNoise_finite_on_history
#print axioms ColdStartV13.V0106NativeSourceEntropy.preNoise_finite_on_history
