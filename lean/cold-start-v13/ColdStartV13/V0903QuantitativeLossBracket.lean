import ColdStartV13.V0903QuantitativePrecision
import ColdStartV13.VisitTerminalBracketEndpointBudget
import ColdStartV13.VisitBracketProbability

/-! The two entropy losses are Borel *without* a jointly measurable
selection of the upper likelihoods. Use the translated entropy loss
itself as the test in the exact +2 bracket comparison. -/
namespace ColdStartV13.V0903QuantitativeLossBracket
open Set Real MeasureTheory
open VisitPrecisionAverage (endPoint average)
open OuterTableColumns (bracketMeasure)
open VisitTerminalBracketEndpointBudget (bracket_eq upper_shift)
open scoped ENNReal
noncomputable section

private theorem supported {L:ℝ}:∀ᵐ p ∂bracketMeasure L,p∈Ioc (10:ℝ) (endPoint L):=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

private theorem measured {L:ℝ}(hL:1≤L)(D:ℝ→ℝ)(hD:ContinuousOn D (Icc 10 (endPoint L))):
    Integrable D (bracketMeasure L):=by
  let P:=bracketMeasure L
  let : IsProbabilityMeasure P:=VisitBracketProbability.bracket_probability hL
  let C:=Icc (10:ℝ) (endPoint L)
  have he:C.indicator D=ᵐ[P] D:=(supported (L:=L)).mono (fun p hp=>
    indicator_of_mem (show p∈C from ⟨hp.1.le,hp.2⟩) D)
  exact ((hD.integrableOn_compact (μ:=P) isCompact_Icc).integrable_indicator measurableSet_Icc).congr he

/-- Loss₂(p) is paid at p+2. The extended native cap through the right
endpoint+2 is sufficient. No factor 60 from the clock-row bill appears. -/
theorem shifted {L S:ℝ}(hL:1≤L)(hS:0≤S)(D:ℝ→ℝ)(Ω:ℝ→ℝ≥0∞)
    (cD:ContinuousOn D (Ici 10))(nD:∀p,10≤p→0≤D p)
    (point:∀p,10≤p→ENNReal.ofReal (D p)≤Ω (p+2))
    (cap:∀p∈Icc 10 (endPoint L+2),Ω p≤ENNReal.ofReal ((2:ℝ)^(20*L)*S)):
    ENNReal.ofReal (average L D)≤ENNReal.ofReal (exp 2)*
      ((∫⁻p,Ω p ∂bracketMeasure L)+ENNReal.ofReal ((2:ℝ)^(-4*L)*S)):=by
  let P:=bracketMeasure L
  let : IsProbabilityMeasure P:=VisitBracketProbability.bracket_probability hL
  let K:=(2:ℝ)^(20*L)*S
  let T:=fun p:ℝ=>max 10 (p-2)
  let I:=Icc (12:ℝ) (endPoint L+2)
  let f:=I.indicator (D ∘ T)
  have hK:0≤K:=by dsimp [K];positivity
  have mf:Measurable f:=(cD.comp_continuous (continuous_const.max (continuous_id.sub (continuous_const (y:=(2:ℝ)))))
    (fun p=>le_max_left 10 (p-2))).measurable.indicator measurableSet_Icc
  have nf(p:ℝ):0≤f p:=indicator_nonneg (fun z _=>nD (T z) (le_max_left _ _)) _
  have bf(p:ℝ):ENNReal.ofReal (f p)≤Ω p:=by
    by_cases hp:p∈I
    · have u:10≤p-2:=by linarith only [hp.1]
      rw [show f p=D (p-2) from (indicator_of_mem hp _).trans (congrArg D (max_eq_right u))]
      simpa only [sub_add_cancel] using point (p-2) u
    · rw [show f p=0 from indicator_of_notMem hp _,ENNReal.ofReal_zero];exact bot_le
  have bk(p:ℝ):f p≤K:=by
    by_cases hp:p∈I
    · exact (ENNReal.ofReal_le_ofReal_iff hK).1 ((bf p).trans (cap p ⟨by linarith only [hp.1],hp.2⟩))
    · rw [show f p=0 from indicator_of_notMem hp _];exact hK
  have iF:Integrable f P:=Integrable.of_bound mf.aestronglyMeasurable K
    (ae_of_all _ (fun p=>by rw [Real.norm_of_nonneg (nf p)];exact bk p))
  have mean:ENNReal.ofReal (∫p,f p ∂P)≤∫⁻p,Ω p ∂P:=
    (ofReal_integral_eq_lintegral_ofReal iF (ae_of_all _ nf)).le.trans (lintegral_mono bf)
  have trans:(fun p=>f (p+2))=ᵐ[P] D:=by
    filter_upwards [supported (L:=L)] with p hp
    have hi:p+2∈I:=⟨by linarith only [hp.1],by linarith only [hp.2]⟩
    rw [show f (p+2)=D (max 10 ((p+2)-2)) from indicator_of_mem hi _,add_sub_cancel_right,max_eq_right hp.1.le]
  have h:=upper_shift hL hS f mf nf bk
  rw [integral_congr_ae trans] at h
  rw [←bracket_eq hL]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (exp_nonneg _),ENNReal.ofReal_add (integral_nonneg nf) (by positivity)]
  gcongr

/-- Exact precision gain derivative bill using both actual projections.
The combined endpoint is supplied once, not charged again at p+2. -/
theorem actual {L S:ℝ}(hL:1≤L)(hS:0≤S)(D₁ D₂ F:ℝ→ℝ)(Ω:ℝ→ℝ≥0∞)
    (dL:∀p,10≤p→DifferentiableAt ℝ (D₁+D₂) p)
    (c₂:ContinuousOn D₂ (Ici 10))(n₁:∀p,10≤p→0≤D₁ p)(n₂:∀p,10≤p→0≤D₂ p)
    (point₁:∀p,10≤p→ENNReal.ofReal (D₁ p)≤ENNReal.ofReal (1/2)*Ω p)
    (point₂:∀p,10≤p→ENNReal.ofReal (D₂ p)≤Ω (p+2))
    (cap:∀p∈Icc 10 (endPoint L+2),Ω p≤ENNReal.ofReal ((2:ℝ)^(20*L)*S))
    (endpoint:D₁ (endPoint L)+D₂ (endPoint L)≤(2:ℝ)^(20*L)*S)
    (rate:∀p,10≤p→F p=2*(1+p)^2*deriv (D₁+D₂) p)(nF:∀p,10≤p→0≤F p):
    let M:=∫⁻p,Ω p ∂bracketMeasure L
    let I:=ENNReal.ofReal ((2:ℝ)^(-4*L)*S)
    ENNReal.ofReal (average L F)≤ENNReal.ofReal (2*(1+endPoint L)^2)*
      (ENNReal.ofReal (1/2)*M+ENNReal.ofReal (exp 2)*(M+I))+I:=by
  intro M I
  let P:=bracketMeasure L
  let C:=Icc (10:ℝ) (endPoint L)
  have cS:ContinuousOn (D₁+D₂) (Ici 10):=fun p hp=>(dL p hp).continuousAt.continuousWithinAt
  have c₁:ContinuousOn D₁ (Ici 10):=by simpa only [add_sub_cancel_right] using cS.sub c₂
  have i₁:=measured hL D₁ (c₁.mono (fun _ hp=>hp.1))
  have i₂:=measured hL D₂ (c₂.mono (fun _ hp=>hp.1))
  have nn₁:∀ᵐp ∂P,0≤D₁ p:=(supported (L:=L)).mono (fun p hp=>n₁ p hp.1.le)
  have nn₂:∀ᵐp ∂P,0≤D₂ p:=(supported (L:=L)).mono (fun p hp=>n₂ p hp.1.le)
  have a₁:ENNReal.ofReal (∫p,D₁ p ∂P)≤ENNReal.ofReal (1/2)*M:=by
    rw [ofReal_integral_eq_lintegral_ofReal i₁ nn₁]
    apply (lintegral_mono_ae ((supported (L:=L)).mono (fun p hp=>point₁ p hp.1.le))).trans
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le
  have a₂:=shifted hL hS D₂ Ω c₂ n₂ point₂ cap
  rw [←bracket_eq hL] at a₂
  have h:=V0903QuantitativePrecision.dissipate (D₁+D₂) F hL hS dL (fun p hp=>add_nonneg (n₁ p hp) (n₂ p hp)) endpoint rate nF
  rw [←bracket_eq hL (D₁+D₂),show (∫p,(D₁+D₂) p ∂P)=(∫p,D₁ p ∂P)+(∫p,D₂ p ∂P) from integral_add i₁ i₂] at h
  have e₁:=integral_nonneg_of_ae nn₁
  have e₂:=integral_nonneg_of_ae nn₂
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (add_nonneg e₁ e₂)) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add e₁ e₂]
  gcongr
end
end ColdStartV13.V0903QuantitativeLossBracket
#assert_standard_axioms ColdStartV13.V0903QuantitativeLossBracket.shifted
#assert_standard_axioms ColdStartV13.V0903QuantitativeLossBracket.actual
