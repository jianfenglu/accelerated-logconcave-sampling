import ColdStartV13.VisitImpulseLocalObservedContribution
import ColdStartV13.VisitImpulseLocalClockPrefixAverage
import ColdStartV13.VisitImpulseNativeLocalRuleFibre

/-! The actual signed local clock contribution of §6.5 at one original
address: exact quadrature, true tape conditional expectation, negligible
opening and the same O_q(aT) quantitative four-energy price. -/
namespace ColdStartV13.VisitImpulseLocalClockOmegaFinal
open Set Finset MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.Quadrature ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitImpulseLocalClockNativeParameters ColdStartV13.VisitImpulseLocalClockOriginOmega
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseLocalClockOmegaJoint
open ColdStartV13.VisitImpulseLocalClockFixedPrice ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitImpulseLocalClockPrefixAverage
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientPrecisionCeiling
open ColdStartV13.VisitTerminalCharts ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d:ℕ}

theorem sum_avg (C:Data d) (Λ:Measure ((V (Fin d))×(V (Fin d)))) [IsProbabilityMeasure Λ] (step:ℕ)
    (F G:ℝ→(V (Fin d))→ℝ→ℝ≥0∞)
    (hG:Measurable (fun h:((ℝ×V (Fin d))×ℝ)=>G h.1.1 h.1.2 (max 10 h.2))) :
    avg C step Λ (fun s x p=>F s x p+G s x p)=avg C step Λ F+avg C step Λ G :=by
  let B:=bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure B:=VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hG₂:Measurable (fun h:ℝ×(V (Fin d))=>∫⁻p,G h.1 h.2 (max 10 p) ∂B):=hG.lintegral_prod_right'
  have hG₁:Measurable (fun s:ℝ=>∫⁻x,∫⁻p,G s x (max 10 p) ∂B ∂Λ.fst):=hG₂.lintegral_prod_right'
  have hS(s:ℝ)(x:(V (Fin d))):Measurable (fun p:ℝ=>G s x (max 10 p)):=by
    have he : Measurable (fun p:ℝ=>((s,x),p)) := measurable_const.prodMk measurable_id
    exact hG.comp he
  have hT(s:ℝ):Measurable (fun x:(V (Fin d))=>∫⁻p,G s x (max 10 p) ∂B):=by
    have he : Measurable (fun x:V (Fin d)=>(s,x)) := measurable_const.prodMk measurable_id
    exact hG₂.comp he
  have e₁ (s:ℝ) (x:V (Fin d)) :
      (∫⁻p,F s x (max 10 p)+G s x (max 10 p) ∂B) =
      (∫⁻p,F s x (max 10 p) ∂B)+(∫⁻p,G s x (max 10 p) ∂B) :=
    lintegral_add_right _ (hS s x)
  have e₂ (s:ℝ) :
      (∫⁻x, (∫⁻p,F s x (max 10 p) ∂B)+(∫⁻p,G s x (max 10 p) ∂B) ∂Λ.fst) =
      (∫⁻x,∫⁻p,F s x (max 10 p) ∂B ∂Λ.fst)+(∫⁻x,∫⁻p,G s x (max 10 p) ∂B ∂Λ.fst) :=
    lintegral_add_right _ (hT s)
  unfold avg
  calc
    _ = (∫⁻ s, ((∫⁻ x,∫⁻ p,F s x (max 10 p) ∂B ∂Λ.fst)+
          (∫⁻ x,∫⁻ p,G s x (max 10 p) ∂B ∂Λ.fst)) ∂ClockSurvivalTablePrice.survivalMeasure d step) :=
        lintegral_congr (fun s=>(lintegral_congr (e₁ s)).trans (e₂ s))
    _ = _ := lintegral_add_right _ hG₁

set_option maxHeartbeats 500000 in
theorem actual : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure ((V (Fin d))×(V (Fin d)))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤) (step:ℕ) (Ipos:ℝ≥0∞)
    {t₀:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2))
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H),
    let T:=C.maximum step Λ+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*ClockScheduledHstarPrice.Data.excess Λ ν+
      ENNReal.ofReal ((base C)⁻¹^2)
    avg C step Λ (contribution C Λ i a ζ)≤
      (2+ENNReal.ofReal (3*cap C))*ENNReal.ofReal C.a*T+fixedBudget C step Λ ν Ipos :=by
  obtain ⟨A₁,H₁⟩:=VisitImpulseNativeLocalRuleFibre.actual
  obtain ⟨A₂,H₂⟩:=VisitImpulseLocalClockOriginOmega.averaged
  obtain ⟨A₃,H₃⟩:=VisitImpulseLocalClockPrefixAverage.actual
  let Amin:=max A₁ (max A₂ A₃)
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL step Ipos t₀ ht₀ i a ζ T
  have h₁:A₁≤C.A:=(le_max_left _ _).trans hA
  have h₂:A₂≤C.A:=(le_max_left _ _).trans ((le_max_right _ _).trans hA)
  have h₃:A₃≤C.A:=(le_max_right _ _).trans ((le_max_right _ _).trans hA)
  let P:=prefixCost C Λ i a ζ
  have hP:Measurable (fun h:((ℝ×V (Fin d))×ℝ)=>P h.1.1 h.1.2 (max 10 h.2)):=
    VisitImpulseLocalClockPrefixAverage.meas C Λ i a ζ
  have hK:avg C step Λ P≤fixedBudget C step Λ ν Ipos:=
    H₃ C h₃ Λ ν hKL step Ipos ht₀ i a ζ
  have hFold:avg C step Λ (contribution C Λ i a ζ)≤
      avg C step Λ (fun s x p=>opening C Λ i a ζ s x p+P s x p):=by
    unfold avg
    apply lintegral_mono_ae
    filter_upwards [support_length C step] with s hs
    apply lintegral_mono_ae
    filter_upwards [fibre_finite Λ ν hKL] with x hx
    apply lintegral_mono
    intro p
    simpa only [contribution,P,prefixCost,clip_eq hs] using H₁ C h₁ Λ x hx i a ζ hs (le_max_left 10 p)
  exact (hFold.trans_eq (sum_avg C Λ step _ _ hP)).trans
    (add_le_add (H₂ C h₂ step Λ ν hKL i a ζ) hK)

end
end ColdStartV13.VisitImpulseLocalClockOmegaFinal
#print axioms ColdStartV13.VisitImpulseLocalClockOmegaFinal.actual
