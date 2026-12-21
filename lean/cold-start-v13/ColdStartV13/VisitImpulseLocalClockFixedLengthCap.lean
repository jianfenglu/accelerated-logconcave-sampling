import ColdStartV13.VisitImpulseLocalHessianBracketCap
import ColdStartV13.VisitImpulseLocalClockEndpointBracketCap

/-! Coarse uniform-in-length control of the genuine signed time slice
after the exact history and precision laws. It is only a tail guard;
the sharp surviving-length Ω price is proved separately. -/
namespace ColdStartV13.VisitImpulseLocalClockFixedLengthCap
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitTerminalSourceTable ColdStartV13.VisitTerminalNativeFubini
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitImpulseLocalClockNativeParameters
open ColdStartV13.VisitImpulseLocalHessianBracketCap ColdStartV13.VisitImpulseLocalClockPointCap
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d:ℕ}

def bound (C:Data d) (Λ:Measure (V (Fin d)×V (Fin d))) (ν:Measure (V (Fin d))):ℝ≥0∞ :=
  2*(ENNReal.ofReal C.a*(multiplier C*ClockScheduledHstarPrice.Data.excess Λ ν))+
    budget C Λ ν .residual+budget C Λ ν .vel

theorem finite (C:Data d) (Λ:Measure (V (Fin d)×V (Fin d))) (ν:Measure (V (Fin d))):
    bound C Λ ν<⊤:=by
  unfold bound multiplier budget ClockScheduledHstarPrice.Data.excess
  have hV:=VisitTerminalCrudeBill.finiteL C .vel
  have hR:=VisitTerminalCrudeBill.finiteL C .residual
  finiteness

set_option maxHeartbeats 450000 in
theorem actual : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤)
    {t₀ t:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2)) (_ht:t∈Icc (0:ℝ) 1)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H)
    {s:ℝ} (_hs:s∈Ioc (0:ℝ) (1/16)),
    (∫⁻x,∫⁻p,ENNReal.ofReal |signed C Λ i a ζ s x (max 10 p) t| ∂bracketMeasure (C.L:ℝ) ∂Λ.fst)≤bound C Λ ν :=by
  obtain ⟨Amin,HA⟩:=VisitImpulseLocalClockEndpointBracketCap.actual
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL t₀ t ht₀ ht i a ζ s hs
  let A:=V (Fin d)×ℝ
  let u:C.ClockChoice:=fun _ _=>⟨t,ht⟩
  let B:=bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure B:=VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let ρ:=Λ.fst.prod B
  let I:A→ℝ≥0∞:=fun h=>rowCost C t₀ u (Λ.condKernel h.1) h.1 ζ s (max 10 h.2) (prefixAddr C i a)
  let O:A→ℝ≥0∞:=fun h=>rowCost C t₀ u (Λ.condKernel h.1) h.1 ζ s (max 10 h.2) (output C i a)
  let D:A→ℝ≥0∞:=fun h=>deltaSq C Λ i a ζ s h.1 (max 10 h.2) t
  let R:A→ℝ≥0∞:=fun h=>residualSq C Λ i a ζ s h.1 (max 10 h.2) t
  let F:A→ℝ≥0∞:=fun h=>ENNReal.ofReal |signed C Λ i a ζ s h.1 (max 10 h.2) t|
  let P:A→(ℝ×V (Fin d))×ℝ:=fun h=>((s,h.1),h.2)
  have hP:Measurable P:=(measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hs':clip (1/16) s=s:=clip_eq ⟨hs.1.le,hs.2⟩
  have hr(j:C.Idx):Measurable (fun h:A=>rowCost C t₀ u (Λ.condKernel h.1) h.1 ζ s (max 10 h.2) j):=by
    simpa only [hs'] using rendered_initial C ht₀ u Λ (Prod.fst:A→V (Fin d)) measurable_fst ζ
      (fun _=>s) Prod.snd measurable_const measurable_snd j
  have hI:Measurable I:=hr _
  have hO:Measurable O:=hr _
  obtain ⟨hDs,hRs⟩:=VisitImpulseLocalClockOmegaSlices.end_meas C Λ i a ζ t
  have eD:D=(fun h=>deltaSq C Λ i a ζ (clip (1/16) h.1.1) h.1.2 (max 10 h.2) t) ∘ P:=by
    funext h
    change deltaSq C Λ i a ζ s h.1 (max 10 h.2) t=
      deltaSq C Λ i a ζ (clip (1/16) s) h.1 (max 10 h.2) t
    rw [hs']
  have eR:R=(fun h=>residualSq C Λ i a ζ (clip (1/16) h.1.1) h.1.2 (max 10 h.2) t) ∘ P:=by
    funext h
    change residualSq C Λ i a ζ s h.1 (max 10 h.2) t=
      residualSq C Λ i a ζ (clip (1/16) s) h.1 (max 10 h.2) t
    rw [hs']
  have hD:Measurable D:=eD.symm ▸ hDs.comp hP
  have hR:Measurable R:=eR.symm ▸ hRs.comp hP
  let Q:A→((ℝ×V (Fin d))×ℝ)×ℝ:=fun h=>(P h,t)
  have hQ:Measurable Q:=hP.prodMk measurable_const
  let F₀:=fun q:((ℝ×V (Fin d))×ℝ)×ℝ=>
    ENNReal.ofReal |signed C Λ i a ζ (clip (1/16) q.1.1.1) q.1.1.2 (max 10 q.1.2) q.2|
  have hmF₀:Measurable F₀:=(continuous_abs.measurable.comp (joint_meas C Λ i a ζ).1).ennreal_ofReal
  have eF:F=F₀ ∘ Q:=by
    funext h
    change ENNReal.ofReal |signed C Λ i a ζ s h.1 (max 10 h.2) t|=
      ENNReal.ofReal |signed C Λ i a ζ (clip (1/16) s) h.1 (max 10 h.2) t|
    rw [hs']
  have hF:Measurable F:=eF.symm ▸ hmF₀.comp hQ
  let K:=multiplier C*ClockScheduledHstarPrice.Data.excess Λ ν
  have bI:(∫⁻h,I h ∂ρ)≤K:=by
    rw [lintegral_prod _ hI.aemeasurable]
    exact VisitImpulseLocalHessianBracketCap.actual C ht₀ u Λ ν hKL ζ s ⟨hs.1.le,hs.2⟩ _
  have bO:(∫⁻h,O h ∂ρ)≤K:=by
    rw [lintegral_prod _ hO.aemeasurable]
    exact VisitImpulseLocalHessianBracketCap.actual C ht₀ u Λ ν hKL ζ s ⟨hs.1.le,hs.2⟩ _
  have bD:(∫⁻h,D h ∂ρ)≤budget C Λ ν .vel:=by
    rw [lintegral_prod _ hD.aemeasurable]
    exact (HA C hA Λ ν hKL ht₀ ht i a ζ hs).1
  have bR:(∫⁻h,R h ∂ρ)≤budget C Λ ν .residual:=by
    rw [lintegral_prod _ hR.aemeasurable]
    exact (HA C hA Λ ν hKL ht₀ ht i a ζ hs).2
  have hK:K<⊤:=by unfold K multiplier ClockScheduledHstarPrice.Data.excess; finiteness
  have hV:budget C Λ ν .vel<⊤:=by
    unfold budget
    have h:=VisitTerminalCrudeBill.finiteL C .vel
    finiteness
  have hμ:∀ᵐh:A ∂ρ,klDiv (Λ.condKernel h.1) (stdGaussian (V (Fin d)))≠⊤:=
    (Measure.quasiMeasurePreserving_fst (μ:=Λ.fst) (ν:=B)).ae (fibre_finite Λ ν hKL)
  have aI:=ae_lt_top hI (bI.trans_lt hK).ne
  have aO:=ae_lt_top hO (bO.trans_lt hK).ne
  have aD:=ae_lt_top hD (bD.trans_lt hV).ne
  let k:=ENNReal.ofReal C.a
  change (∫⁻x,∫⁻p,F (x,p) ∂B ∂Λ.fst)≤bound C Λ ν
  rw [←lintegral_prod _ hF.aemeasurable]
  calc
    _≤∫⁻h,(k*I h+R h)+(k*O h+D h) ∂ρ:=by
      apply lintegral_mono_ae
      filter_upwards [hμ,aI,aO,aD] with h hh hi ho hd
      exact VisitImpulseLocalClockNativePointPrice.actual C ht₀ Λ h.1 hh i a ζ ⟨hs.1.le,hs.2⟩
        (le_max_left 10 h.2) ht hd hi ho
    _=(k*(∫⁻h,I h ∂ρ)+(∫⁻h,R h ∂ρ))+(k*(∫⁻h,O h ∂ρ)+(∫⁻h,D h ∂ρ)):=by
      have ho:Measurable (fun h=>k*O h+D h):=(measurable_const.mul hO).add hD
      rw [lintegral_add_right (μ:=ρ) (fun h=>k*I h+R h) ho,
        lintegral_add_right (μ:=ρ) (fun h=>k*I h) hR,
        lintegral_add_right (μ:=ρ) (fun h=>k*O h) hD]
      have hk:k≠⊤:=ENNReal.ofReal_ne_top
      rw [lintegral_const_mul' (μ:=ρ) k I hk,lintegral_const_mul' (μ:=ρ) k O hk]
    _≤(k*K+budget C Λ ν .residual)+(k*K+budget C Λ ν .vel):=
      add_le_add (add_le_add (mul_le_mul' (le_refl k) bI) bR)
        (add_le_add (mul_le_mul' (le_refl k) bO) bD)
    _=_:=by unfold bound; ring

end
end ColdStartV13.VisitImpulseLocalClockFixedLengthCap
#print axioms ColdStartV13.VisitImpulseLocalClockFixedLengthCap.finite
#print axioms ColdStartV13.VisitImpulseLocalClockFixedLengthCap.actual
