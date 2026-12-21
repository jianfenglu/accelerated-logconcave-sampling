import ColdStartV13.VisitCoefficientActualInitialOrigin

namespace ColdStartV13.VisitCoefficientActualInitialFreshTarget
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientInitialFitOrigin
open ColdStartV13.VisitCoefficientInitialDyadicFresh ColdStartV13.VisitCoefficientInitialOmega
open scoped ENNReal
noncomputable section

/-- Pointwise initial zero at any prescribed absolute exponent, by the
original two strict numerical Fejér reads; no fit input remains. -/
theorem actual (target:ℕ):
    ∃Amin:ℕ,∀{d:ℕ}(C:Data d),Amin≤C.A→∀(_i:Root C.p)(_a:Prefix C.p C.H)
      {t:ℝ},t∈Icc (0:ℝ) (1/2)→
      ∀(Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ζ:Reduction C.p C.H)
      (x:V (Fin d)) {p:ℝ},10≤p→
      scoreEnergy C t Λ ζ 0 x p≤ENNReal.ofReal ((base C)⁻¹^target) ∧
      deltaEnergy C t Λ ζ 0 x p≤ENNReal.ofReal ((base C)⁻¹^target):=by
  obtain ⟨J,hJ⟩:=VisitCoefficientInitialDyadicFresh.all target
  refine ⟨max 6602 (2*(J+3)+1),?_⟩
  intro d C hA i a t ht Λ _ ζ x p hp
  have H:=VisitCoefficientActualInitialOrigin.native C i a J
    ((le_max_left _ _).trans hA) ((le_max_right _ _).trans hA)
  obtain ⟨S,hS,hfit⟩:=fixed_tape C H
  exact hJ C i a t ht S hS (fun y=>(hfit t ht y).1) (fun y=>(hfit t ht y).2) Λ ζ x hp
end
end ColdStartV13.VisitCoefficientActualInitialFreshTarget
#print axioms ColdStartV13.VisitCoefficientActualInitialFreshTarget.actual
