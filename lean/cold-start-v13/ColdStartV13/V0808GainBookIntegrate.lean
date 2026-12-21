import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainBookTrueAverage
import ColdStartV13.V0808GainBookSignedAverage

/-! Integrate the actual Hilbert score on both original length
measures. Only the nonnegative finite bank majorants need joint
measurability. The unscaled physical residual itself is neither
reselected nor replaced by any new density. -/
namespace ColdStartV13.V0808GainBookIntegrate
open Set MeasureTheory
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen clip_eq survival_support)
open ColdStartV13.VisitCoefficientOmegaResidual (supportP)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open scoped ENNReal
noncomputable section
variable {d : ℕ}

private theorem law_bound (C : Data d) (η : Measure ℝ)
    (hη : ∀ᵐ s ∂η,s∈Icc (0:ℝ) (1/16)) (V F₀ F₁ : ℝ→ℝ→ℝ≥0∞)
    (hF₀ : Measurable (fun sp : ℝ×ℝ=>F₀ (clipLen sp.1) (max 10 sp.2)))
    (_hF₁ : Measurable (fun sp : ℝ×ℝ=>F₁ (clipLen sp.1) (max 10 sp.2)))
    (hp : ∀ s∈Icc (0:ℝ) (1/16),∀ p,10≤p→V s p≤F₀ s p+F₁ s p) :
    (∫⁻s,∫⁻p,V s (max 10 p)∂bracketMeasure C.L ∂η) ≤
      (∫⁻s,∫⁻p,F₀ (clipLen s) (max 10 p)∂bracketMeasure C.L ∂η)+
      (∫⁻s,∫⁻p,F₁ (clipLen s) (max 10 p)∂bracketMeasure C.L ∂η) := by
  let b := bracketMeasure C.L
  let : SFinite b := by unfold b bracketMeasure; infer_instance
  let f₀ := fun s p=>F₀ (clipLen s) (max 10 p)
  let f₁ := fun s p=>F₁ (clipLen s) (max 10 p)
  have h0 (s : ℝ) : Measurable (f₀ s) := hF₀.comp (measurable_const.prodMk measurable_id)
  have hP : Measurable (fun s=>∫⁻p,f₀ s p∂b) := hF₀.lintegral_prod_right'
  calc
    _≤∫⁻s,∫⁻p,f₀ s p+f₁ s p∂b ∂η := by
      apply lintegral_mono_ae
      filter_upwards [hη] with s hs
      apply lintegral_mono_ae
      filter_upwards [supportP C] with p hP
      simp only [f₀,f₁,clip_eq hs]
      exact hp s hs _ (le_max_left _ _)
    _=∫⁻s,(∫⁻p,f₀ s p∂b)+(∫⁻p,f₁ s p∂b)∂η := by
      apply lintegral_congr
      intro s
      exact lintegral_add_left (h0 s) _
    _=_ := lintegral_add_left hP _

/-- Ω and actual sampled-length Av, with no approximation in either
measure. The same hypotheses use the same original phase Γ at every
deterministic length and precision on the support. -/
theorem two (C : Data d) (step : ℕ) (V F₀ F₁ : ℝ→ℝ→ℝ≥0∞)
    (hF₀ : Measurable (fun sp : ℝ×ℝ=>F₀ (clipLen sp.1) (max 10 sp.2)))
    (hF₁ : Measurable (fun sp : ℝ×ℝ=>F₁ (clipLen sp.1) (max 10 sp.2)))
    (hp : ∀ s∈Icc (0:ℝ) (1/16),∀ p,10≤p→V s p≤F₀ s p+F₁ s p) :
    let Ω := fun f : ℝ→ℝ→ℝ≥0∞=>∫⁻s,∫⁻p,f s (max 10 p)∂bracketMeasure C.L ∂survivalMeasure d step
    let Av := fun f : ℝ→ℝ→ℝ≥0∞=>∫⁻s,∫⁻p,f s (max 10 p)∂bracketMeasure C.L ∂law d step
    Ω V≤Ω F₀+Ω F₁ ∧ Av V≤Av F₀+Av F₁ := by
  intro Ω Av
  have hAv : ∀ᵐ s ∂law d step,s∈Icc (0:ℝ) (1/16) := by
    simpa only [hi] using VisitInitialLengthAvPrimitive.length_support d step
  constructor
  · have hs := survival_support d step
    refine (law_bound C _ hs V F₀ F₁ hF₀ hF₁ hp).trans_eq ?_
    congr 1 <;>
      (apply lintegral_congr_ae; filter_upwards [hs] with s hs'; rw [clip_eq hs'])
  · refine (law_bound C _ hAv V F₀ F₁ hF₀ hF₁ hp).trans_eq ?_
    congr 1 <;>
      (apply lintegral_congr_ae; filter_upwards [hAv] with s hs'; rw [clip_eq hs'])

#assert_standard_axioms ColdStartV13.V0808GainBookIntegrate.two
end
end ColdStartV13.V0808GainBookIntegrate
