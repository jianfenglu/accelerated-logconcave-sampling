import ColdStartV13.VisitImpulseLocalClockPointCap
import ColdStartV13.VisitImpulseLocalClockOmegaSlices

/-! The endpoint pieces of the original signed local test are uniformly
bounded after the actual precision bracket and history integration,
at any true sampled length and any original unit clock time. -/
namespace ColdStartV13.VisitImpulseLocalClockEndpointBracketCap
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitImpulseLocalClockNativeParameters
open ColdStartV13.VisitImpulseLocalClockPointCap
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

theorem actual : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤)
    {t₀ t:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2)) (_ht:t∈Icc (0:ℝ) 1)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H)
    {s:ℝ} (_hs:s∈Ioc (0:ℝ) (1/16)),
    (∫⁻x,∫⁻p,deltaSq C Λ i a ζ s x (max 10 p) t ∂bracketMeasure (C.L:ℝ) ∂Λ.fst)≤budget C Λ ν .vel ∧
    (∫⁻x,∫⁻p,residualSq C Λ i a ζ s x (max 10 p) t ∂bracketMeasure (C.L:ℝ) ∂Λ.fst)≤budget C Λ ν .residual :=by
  obtain ⟨Amin,HA⟩:=VisitImpulseLocalClockPointCap.actual
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL t₀ t ht₀ ht i a ζ s hs
  let B:=bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure B:=VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let P:V (Fin d)×ℝ→(ℝ×V (Fin d))×ℝ:=fun q=>((s,q.1),q.2)
  have hP:Measurable P:=(measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hs':clip (1/16) s=s:=clip_eq ⟨hs.1.le,hs.2⟩
  let D:=fun x p=>deltaSq C Λ i a ζ s x (max 10 p) t
  let R:=fun x p=>residualSq C Λ i a ζ s x (max 10 p) t
  obtain ⟨hD,hR⟩:=VisitImpulseLocalClockOmegaSlices.end_meas C Λ i a ζ t
  have hDe:Function.uncurry D=(fun h=>deltaSq C Λ i a ζ (clip (1/16) h.1.1) h.1.2 (max 10 h.2) t) ∘ P:=by
    funext q
    change deltaSq C Λ i a ζ s q.1 (max 10 q.2) t=
      deltaSq C Λ i a ζ (clip (1/16) s) q.1 (max 10 q.2) t
    rw [hs']
  have hRe:Function.uncurry R=(fun h=>residualSq C Λ i a ζ (clip (1/16) h.1.1) h.1.2 (max 10 h.2) t) ∘ P:=by
    funext q
    change residualSq C Λ i a ζ s q.1 (max 10 q.2) t=
      residualSq C Λ i a ζ (clip (1/16) s) q.1 (max 10 q.2) t
    rw [hs']
  have hDm:Measurable (Function.uncurry D):=hDe.symm ▸ hD.comp hP
  have hRm:Measurable (Function.uncurry R):=hRe.symm ▸ hR.comp hP
  constructor
  · change (∫⁻x,∫⁻p,D x p ∂B ∂Λ.fst)≤budget C Λ ν .vel
    rw [lintegral_lintegral_swap hDm.aemeasurable]
    calc
      _≤∫⁻_p:ℝ,budget C Λ ν .vel ∂B:=by
        apply lintegral_mono_ae
        filter_upwards [supportP C] with p hp
        simp only [D,max_eq_right hp.1.le]
        exact (HA C hA Λ ν hKL ht₀ ht i a ζ hs hp.1.le (by linarith [hp.2])).1
      _=_:=by simp
  · change (∫⁻x,∫⁻p,R x p ∂B ∂Λ.fst)≤budget C Λ ν .residual
    rw [lintegral_lintegral_swap hRm.aemeasurable]
    calc
      _≤∫⁻_p:ℝ,budget C Λ ν .residual ∂B:=by
        apply lintegral_mono_ae
        filter_upwards [supportP C] with p hp
        simp only [R,max_eq_right hp.1.le]
        exact (HA C hA Λ ν hKL ht₀ ht i a ζ hs hp.1.le (by linarith [hp.2])).2
      _=_:=by simp

end
end ColdStartV13.VisitImpulseLocalClockEndpointBracketCap
#print axioms ColdStartV13.VisitImpulseLocalClockEndpointBracketCap.actual
