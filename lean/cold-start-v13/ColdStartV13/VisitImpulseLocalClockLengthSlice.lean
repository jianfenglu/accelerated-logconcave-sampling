import ColdStartV13.VisitImpulseLocalClockFixedLengthCap
import ColdStartV13.VisitImpulseLocalClockPrefixAverage

/-! The original position and finite-precision parameters at one fixed
physical length. Their product is only the outer averaging law: the
actual raw conditional tape and the signed expectation still depend on
both coordinates at that length. -/
namespace ColdStartV13.VisitImpulseLocalClockLengthSlice
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitImpulseLocalClockNativeParameters
open ColdStartV13.VisitImpulseLocalClockPrefixAverage ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "A"=>E×ℝ

def law (C:Data d) (Λ:Measure (E×E)):Measure A:=Λ.fst.prod (bracketMeasure (C.L:ℝ))

instance finite (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] :
    IsFiniteMeasure (law C Λ):=by
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)):=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  unfold law
  infer_instance

def observe (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) (s:ℝ) (h:A) (t:ℝ):ℝ:=
  signed C Λ i a ζ s h.1 (max 10 h.2) t

theorem observe_meas (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s:ℝ} (hs:s∈Icc (0:ℝ) (1/16)):
    Measurable (Function.uncurry (observe C Λ i a ζ s)):=by
  let P:A→(ℝ×E)×ℝ:=fun h=>((s,h.1),h.2)
  have hP:Measurable P:=(measurable_const.prodMk measurable_fst).prodMk measurable_snd
  let Q:A×ℝ→((ℝ×E)×ℝ)×ℝ:=fun h=>(P h.1,h.2)
  have hQ:Measurable Q:=(hP.comp measurable_fst).prodMk measurable_snd
  let F₀:=fun q:((ℝ×E)×ℝ)×ℝ=>
    signed C Λ i a ζ (clip (1/16) q.1.1.1) q.1.1.2 (max 10 q.1.2) q.2
  have hmF₀:Measurable F₀:=(joint_meas C Λ i a ζ).1
  have eF:Function.uncurry (observe C Λ i a ζ s)=F₀ ∘ Q:=by
    funext h
    change signed C Λ i a ζ s h.1.1 (max 10 h.1.2) h.2=
      signed C Λ i a ζ (clip (1/16) s) h.1.1 (max 10 h.1.2) h.2
    rw [clip_eq hs]
  rw [eF]
  exact hmF₀.comp hQ

theorem observe_integrable (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (ν:Measure E) [IsProbabilityMeasure ν] (hKL:klDiv Λ (ν.prod (stdGaussian E))≠⊤)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s:ℝ} (hs:s∈Icc (0:ℝ) (1/16)):
    ∀ᵐh:A ∂law C Λ,IntegrableOn (observe C Λ i a ζ s h) (Ioc (0:ℝ) 1) :=by
  let B:=bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure B:=VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hx:∀ᵐh:A ∂law C Λ,klDiv (Λ.condKernel h.1) (stdGaussian E)≠⊤:=
    (Measure.quasiMeasurePreserving_fst (μ:=Λ.fst) (ν:=B)).ae (fibre_finite Λ ν hKL)
  filter_upwards [hx] with h hk
  exact (VisitImpulseLocalClockFibreFubini.actual C Λ h.1 hk i a ζ hs
    (le_max_left 10 h.2) 1 le_rfl).2.1

theorem product_cost (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (F:A→ℝ≥0∞) (hF:Measurable F):
    (∫⁻h:A,F h ∂law C Λ)=
      ∫⁻x,∫⁻p,F (x,p) ∂bracketMeasure (C.L:ℝ) ∂Λ.fst:=by
  let B:=bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure B:=VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  exact lintegral_prod _ hF.aemeasurable

end
end ColdStartV13.VisitImpulseLocalClockLengthSlice
#print axioms ColdStartV13.VisitImpulseLocalClockLengthSlice.observe_meas
#print axioms ColdStartV13.VisitImpulseLocalClockLengthSlice.observe_integrable
#print axioms ColdStartV13.VisitImpulseLocalClockLengthSlice.product_cost
