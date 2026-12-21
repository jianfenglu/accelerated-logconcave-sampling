import ColdStartV13.V0903QuantitativeLossBracket

/-! First signed projection after the real precision average. Integrability
of F comes from its identification with the derivative of the *same* loss;
no Borel selection of upper likelihoods in both variables is presumed. -/
namespace ColdStartV13.V0903QuantitativeSignedBracket
open Real Set Filter MeasureTheory
open VisitPrecisionAverage (average endPoint normalization normalization_pos)
open OuterTableColumns (bracketMeasure)
open VisitTerminalBracketEndpointBudget (bracket_eq)
open scoped ENNReal Topology
noncomputable section

theorem rate_integrable {L:ℝ}(hL:1≤L)(D F:ℝ→ℝ)
    (hD:∀p,10≤p→DifferentiableAt ℝ D p)(hF:∀p,10≤p→0≤F p)
    (rate:∀p,10≤p→F p=2*(1+p)^2*deriv D p):
    Integrable F (bracketMeasure L):=by
  let k:=endPoint L
  let g:=fun p:ℝ=>exp (-p)/normalization L*(2*(1+p)^2)
  let e:=fun x:ℝ=>D (max 10 x)
  have hk:10≤k:=by unfold k endPoint;linarith
  have hc:Continuous e:=(show ContinuousOn D (Ici 10) from fun t ht=>
    (hD t ht).continuousAt.continuousWithinAt).comp_continuous (continuous_const.max continuous_id) (fun x=>show (10:ℝ)≤max 10 x from le_max_left _ _)
  have dr(p:ℝ)(hp:p∈Ioo 10 k):HasDerivAt e (deriv D p) p:=
    (hD p hp.1.le).hasDerivAt.congr_of_eventuallyEq <| (eventually_gt_nhds hp.1).mono
      (fun t ht=>congrArg D (max_eq_right ht.le))
  have nn(p:ℝ)(hp:p∈Ioo 10 k):0≤deriv D p:=by
    have h:=hF p hp.1.le
    rw [rate p hp.1.le] at h
    exact nonneg_of_mul_nonneg_right h (by have := hp.1;positivity)
  have id:IntervalIntegrable (deriv D) volume 10 k:=by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hc.continuousOn
    · simpa only [min_eq_left hk,max_eq_right hk] using dr
    · simpa only [min_eq_left hk,max_eq_right hk] using nn
  have gi:IntervalIntegrable (g*deriv D) volume 10 k:=id.continuousOn_mul
    (show Continuous g from by unfold g;fun_prop).continuousOn
  let w:=fun p:ℝ=>ENNReal.ofReal (exp (-p)/normalization L)
  have mw:Measurable w:=by unfold w;fun_prop
  apply (integrable_withDensity_iff_integrable_smul' mw (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))).2
  exact gi.1.congr <| (ae_restrict_mem measurableSet_Ioc).mono (fun p hp=>by
    change g p*deriv D p=(w p).toReal • F p
    rw [show (w p).toReal=exp (-p)/normalization L from ENNReal.toReal_ofReal (div_nonneg (exp_nonneg _) (normalization_pos hL).le),
      smul_eq_mul,rate p hp.1.le];unfold g;ring)

theorem actual {L:ℝ}(hL:1≤L)(A B D F:ℝ→ℝ)(Ω:ℝ→ℝ≥0∞)
    (iA:Integrable A (bracketMeasure L))(iB:Integrable B (bracketMeasure L))
    (hD:∀p,10≤p→DifferentiableAt ℝ D p)(hF:∀p,10≤p→0≤F p)
    (rate:∀p,10≤p→F p=2*(1+p)^2*deriv D p)
    (point:∀p∈Ioc 10 (endPoint L), Ω p≠⊤ → |A p-B p|≤(Ω p).toReal+F p):
    ENNReal.ofReal |average L A-average L B|≤
      (∫⁻p,Ω p ∂bracketMeasure L)+ENNReal.ofReal (average L F):=by
  let μ:=bracketMeasure L
  have supp:∀ᵐ p ∂μ,p∈Ioc (10:ℝ) (endPoint L):=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have fi:=rate_integrable hL D F hD hF rate
  have en:∀ᵐ p ∂μ,0≤F p:=supp.mono (fun p hp=>hF p hp.1.le)
  rw [←bracket_eq hL A,←bracket_eq hL B,←bracket_eq hL F,←integral_sub iA iB]
  apply (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans
  have absI:Integrable (fun p=>|A p-B p|) (bracketMeasure L):=(iA.sub iB).abs
  rw [ofReal_integral_eq_lintegral_ofReal absI (ae_of_all _ fun _=>abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal fi en,←lintegral_add_right' Ω fi.aemeasurable.ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [supp] with p hp
  by_cases fin:Ω p=⊤
  · simp [fin]
  · have q:=ENNReal.ofReal_le_ofReal (point p hp fin)
    rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg (hF p hp.1.le),ENNReal.ofReal_toReal fin] at q
end
end ColdStartV13.V0903QuantitativeSignedBracket
#assert_standard_axioms ColdStartV13.V0903QuantitativeSignedBracket.rate_integrable
#assert_standard_axioms ColdStartV13.V0903QuantitativeSignedBracket.actual
