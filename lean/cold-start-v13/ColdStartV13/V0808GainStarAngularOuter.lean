import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808StarCompactGainFTC
import ColdStartV13.V0808StarCompactGainRateBorel
import ColdStartV13.V0808PaidGainHessian
import ColdStartV13.VisitPostChartClockRank
import ColdStartV13.VisitMixedBracketTail
import ColdStartV13.VisitCoefficientOmegaResidual

/-! Angular FTC followed by Fubini on the original length and precision laws. -/
namespace ColdStartV13.V0808GainStarAngularOuter
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open V0808UniformGainColumn (scaledReduction)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808StarCompactGainDerivative (expected signedRate)
open V0808StarCompactGainInputs (allowed)
open V0808StarCompactGainRateBorel (domain)
open V0808PaidGainHessian (prior)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open ComparisonMomentStep (beforeNoiseLaw)
open V0808CanonicalOldLikelihood (canonical)
open OuterTableColumns (bracketMeasure)
open scoped ContDiff ENNReal ProbabilityTheory MeasureTheory Interval
noncomputable section
variable {d h : ℕ}
local notation "S" C:max => State d (M (Data.p C) h)
local notation "r" => (1-(1/2:ℝ)^2)
local notation "T" => ℝ×ℝ

set_option maxHeartbeats 1300000 in
/-- The angular tape is common across price witnesses. The only quantitative
premise is the signed window price at each angle; no absolute value is taken
inside the physical conditional expectation. -/
theorem actual (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    (hX : ∀ y : S C,(E y).1=y.1)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1))
    (μ : Measure ℝ) [SFinite μ] (hμ : ∀ᵐ s ∂μ,s∈Icc (0:ℝ) (1/16))
    {B : ℝ} (nB : 0≤B) :
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ
    let ρ := bracketMeasure C.L
    let e := fun q : T=>expected Λ ζ q.1 q.2 E (k q.2) (prior C) r (lift c).adjoint
    let Γ := fun t (q : T)=>observed Λ (scaledReduction ζ (allowed t)) q.1 q.2 rfl E
    let rateTape := fun w : ℝ×T=>∫y,signedRate ζ w.2.1 w.2.2 w.1 E (k w.2.2)
      (prior C) r (lift c).adjoint y ∂Γ w.1 w.2
    let Z := domain.indicator rateTape
    (∀t∈Ioo (0:ℝ) 1,
      Integrable (fun q=>Z (t,q)) (μ.prod ρ) ∧
        (∫q,|Z (t,q)| ∂μ.prod ρ)≤B) →
    let Δ := fun q=>e q 1-e q 0
    Integrable Δ (μ.prod ρ) ∧
      (∫q,|Δ q| ∂μ.prod ρ)≤B ∧
      (∫s,|∫p,Δ (s,p) ∂ρ| ∂μ)≤B := by
  intro ξ Λ ℓ P k ρ e Γ rateTape Z hPaid Δ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  let : IsProbabilityMeasure ρ := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  let angleLaw := (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)
  let ν := μ.prod ρ
  have mZ : Measurable Z := V0808StarCompactGainRateBorel.actual C H hξ hist step ζ E c hStar hX
  have massA : angleLaw univ=1 := by
    unfold angleLaw
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioo]
    norm_num
  have mAbs : Measurable (fun w : ℝ×T=>|Z w|) := by
    simpa only [Real.norm_eq_abs] using mZ.norm
  have hCap : (∫⁻w,ENNReal.ofReal |Z w| ∂angleLaw.prod ν)≤ENNReal.ofReal B := by
    rw [lintegral_prod _ mAbs.ennreal_ofReal.aemeasurable]
    calc
      _≤∫⁻ _ : ℝ,ENNReal.ofReal B ∂angleLaw := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo] with t ht
        obtain ⟨hi,hb⟩ := hPaid t ht
        rw [←ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ (fun _=>abs_nonneg _))]
        exact ENNReal.ofReal_le_ofReal hb
      _=_ := by rw [lintegral_const,massA,mul_one]
  have hI : Integrable Z (angleLaw.prod ν) := by
    refine ⟨mZ.aestronglyMeasurable,?_⟩
    apply (hasFiniteIntegral_iff_norm Z).2
    simpa only [Real.norm_eq_abs] using hCap.trans_lt ENNReal.ofReal_lt_top
  have hCab : (∫w,|Z w| ∂angleLaw.prod ν)≤B := by
    apply (ENNReal.ofReal_le_ofReal_iff nB).mp
    rw [ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ (fun _=>abs_nonneg _))]
    exact hCap
  let J := fun q : T=>∫t,Z (t,q) ∂angleLaw
  let JA := fun q : T=>∫t,|Z (t,q)| ∂angleLaw
  have hJ : Integrable J ν := hI.integral_prod_right
  have hJA : Integrable JA ν := hI.abs.integral_prod_right
  have hSup : ∀ᵐ q ∂ν,q.1∈Icc (0:ℝ) (1/16) ∧ 10≤q.2 :=
    ((Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ρ)).ae hμ).and
      ((Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ρ)).ae
        ((VisitCoefficientOmegaResidual.supportP C).mono (fun _ hp=>hp.1.le)))
  have hRead : Δ=ᵐ[ν] J := by
    filter_upwards [hSup] with q hq
    obtain ⟨_,hFTC⟩ := V0808StarCompactGainFTC.actual C H hξ hist step ζ hq.1 hq.2 E c hStar hX
    change Δ q=∫t,Z (t,q) ∂angleLaw
    rw [show Δ q=∫t in (0:ℝ)..1,rateTape (t,q) from hFTC,
      intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo] with t ht
    exact (Set.indicator_of_mem (show (t,q)∈domain from ⟨ht,hq.1,hq.2⟩) rateTape).symm
  have hΔ : Integrable Δ ν := hJ.congr hRead.symm
  have hAbs : (∫q,|Δ q| ∂ν)≤B := calc
    _=∫q,|J q| ∂ν := integral_congr_ae (hRead.mono (fun q hq=>congrArg abs hq))
    _≤∫q,JA q ∂ν := integral_mono hJ.abs hJA (fun q=>abs_integral_le_integral_abs)
    _=∫w,|Z w| ∂angleLaw.prod ν := (integral_prod_symm _ hI.abs).symm
    _≤B := hCab
  have hP : Integrable (fun s=>∫p,Δ (s,p) ∂ρ) μ := hΔ.integral_prod_left
  have hN : Integrable (fun s=>∫p,|Δ (s,p)| ∂ρ) μ := hΔ.abs.integral_prod_left
  refine ⟨hΔ,hAbs,?_⟩
  calc
    _≤∫s,∫p,|Δ (s,p)| ∂ρ ∂μ := integral_mono hP.abs hN (fun s=>abs_integral_le_integral_abs)
    _=∫q,|Δ q| ∂ν := (integral_prod _ hΔ.abs).symm
    _≤B := hAbs

end
end ColdStartV13.V0808GainStarAngularOuter
#assert_standard_axioms ColdStartV13.V0808GainStarAngularOuter.actual
