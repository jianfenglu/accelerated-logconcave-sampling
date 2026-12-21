import ColdStartV13.VisitImpulseLocalClockShapedPrefix
/-! The literal positive momentum-clock prefix at one fixed physical
length, through a separately named observed source. -/
namespace ColdStartV13.VisitImpulseLocalClockShapedPrefix
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.Quadrature ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitTerminalCharts ColdStartV13.OuterTableColumns
open ColdStartV13.VisitImpulseLocalClockLengthSlice ColdStartV13.VisitImpulseLocalClockPrefixAverage
open ColdStartV13.VisitImpulseLocalClockFixedLengthCap
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "A"=>E×ℝ

theorem history_eq (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s:ℝ} (hs:s∈Icc (0:ℝ) (1/16)):
    (∫⁻h:A,shaped C Λ i a ζ s h ∂law C Λ)=
      ∫⁻x,∫⁻p,prefixCost C Λ i a ζ s x (max 10 p) ∂bracketMeasure (C.L:ℝ) ∂Λ.fst:=by
  let P:A→(ℝ×E)×ℝ:=fun h=>((s,h.1),h.2)
  have hP:Measurable P:=(measurable_const.prodMk measurable_fst).prodMk measurable_snd
  let F₀:((ℝ×E)×ℝ)→ℝ≥0∞:=fun h=>prefixCost C Λ i a ζ h.1.1 h.1.2 (max 10 h.2)
  let F:A→ℝ≥0∞:=F₀ ∘ P
  have hF₀:Measurable F₀:=VisitImpulseLocalClockPrefixAverage.meas C Λ i a ζ
  have hF:Measurable F:=hF₀.comp hP
  let ρ:=law C Λ
  have hEq(h:A):shaped C Λ i a ζ s h=F h:=same_prefix C Λ i a ζ hs h
  have e:(∫⁻h:A,shaped C Λ i a ζ s h ∂ρ)=∫⁻h:A,F h ∂ρ:=lintegral_congr hEq
  change (∫⁻h:A,shaped C Λ i a ζ s h ∂ρ)=
    ∫⁻x,∫⁻p,F (x,p) ∂bracketMeasure (C.L:ℝ) ∂Λ.fst
  exact e.trans (product_cost C Λ F hF)

theorem slice_eq (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s:ℝ} (hs:s∈Icc (0:ℝ) (1/16)) (t:ℝ):
    (∫⁻h:A,ENNReal.ofReal |observe C Λ i a ζ s h t| ∂law C Λ)=
      ∫⁻x,∫⁻p,ENNReal.ofReal |VisitImpulseLocalClockNativeParameters.signed C Λ i a ζ s x (max 10 p) t|
        ∂bracketMeasure (C.L:ℝ) ∂Λ.fst:=by
  let D:=Function.uncurry (observe C Λ i a ζ s)
  let Q:A→A×ℝ:=fun h=>(h,t)
  have hQ:Measurable Q:=measurable_id.prodMk measurable_const
  have hD:Measurable D:=observe_meas C Λ i a ζ hs
  let F:A→ℝ≥0∞:=fun h=>ENNReal.ofReal |(D ∘ Q) h|
  have hM:Measurable F:=(continuous_abs.measurable.comp (hD.comp hQ)).ennreal_ofReal
  exact product_cost C Λ F hM

end
end ColdStartV13.VisitImpulseLocalClockShapedPrefix
#print axioms ColdStartV13.VisitImpulseLocalClockShapedPrefix.history_eq
#print axioms ColdStartV13.VisitImpulseLocalClockShapedPrefix.slice_eq
