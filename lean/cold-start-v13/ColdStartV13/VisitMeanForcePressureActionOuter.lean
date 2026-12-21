import ColdStartV13.VisitMeanForceActionEnvelope
import ColdStartV13.VisitMeanForceCostObservable

namespace ColdStartV13.VisitMeanForcePressureActionBill
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitLengthDensity
open ColdStartV13.OuterTableColumns ColdStartV13.VisitMeanForceSurvivalBudget
open ColdStartV13.VisitMeanForcePaidGainEnvelope
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Positive sampled-length envelope for the original pointwise plan;
the entire observable is measurable without selecting any family of
the underlying couplings. -/
def bill (C : Data d) (u : C.ClockChoice) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsFiniteMeasure Λ] (ξ : ℝ) (z : ℝ×(X×ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal z.1*(∫⁻t in Ioc (0:ℝ) z.1,price C u ζ Λ ξ (t,z.2))


#print axioms bill
end
end ColdStartV13.VisitMeanForcePressureActionBill

namespace ColdStartV13.VisitMeanForcePressureActionOuter
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitLengthDensity
open ColdStartV13.OuterTableColumns ColdStartV13.VisitMeanForceSurvivalBudget
open ColdStartV13.VisitMeanForcePaidGainEnvelope
open ColdStartV13.VisitMeanForcePressureActionBill (bill)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem bill_measurable (C : Data d) (u : C.ClockChoice) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ξ : ℝ) : Measurable (bill C u ζ Λ ξ) := by
  let Z := ℝ×(X×ℝ)
  let a : Z×ℝ→ℝ×(X×ℝ) := fun q=>(q.2,q.1.2)
  have ha : Measurable a := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  let A : Set (Z×ℝ) := {q | 0<q.2} ∩ {q | q.2≤q.1.1}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have ht : (0:ℝ)∈Set.Icc (0:ℝ) (1/2) := by norm_num
  have hp : Measurable (price C u ζ Λ ξ) :=
    (measurable_const.mul (VisitMeanForceCostObservable.score C ζ Λ)).add
      (measurable_const.mul (VisitMeanForceCostObservable.table C ht u ζ Λ))
  let M := A.indicator (price C u ζ Λ ξ ∘ a)
  have hM : Measurable M := (hp.comp ha).indicator hA
  have hInt : (fun z:Z=>∫⁻t,M (z,t))=
      fun z=>∫⁻t in Ioc (0:ℝ) z.1,price C u ζ Λ ξ (t,z.2) := by
    funext z
    have hEq (t : ℝ) : M (z,t) =
        (Ioc (0:ℝ) z.1).indicator (fun t=>price C u ζ Λ ξ (t,z.2)) t := by
      by_cases ht : t∈Ioc (0:ℝ) z.1
      · exact (Set.indicator_of_mem (show (z,t)∈A from ht) _).trans
          (Set.indicator_of_mem ht (fun r : ℝ=>price C u ζ Λ ξ (r,z.2))).symm
      · have hx : (z,t)∉A := ht
        simp only [M,Set.indicator_of_notMem hx,Set.indicator_of_notMem ht]
    simp_rw [hEq]
    rw [lintegral_indicator measurableSet_Ioc]
  have hOut : Measurable (fun z : Z=>ENNReal.ofReal z.1*(∫⁻t,M (z,t))) :=
    measurable_fst.ennreal_ofReal.mul hM.lintegral_prod_right'
  change Measurable (fun z : Z=>ENNReal.ofReal z.1*
    (∫⁻t in Ioc (0:ℝ) z.1,price C u ζ Λ ξ (t,z.2)))
  simpa only [congrFun hInt] using hOut

/-- Precise way to remove the auxiliary bracket from an upper bound
on an original comparison observable independent of that precision.
No measurability of the pressure is assumed for this one-sided bound;
the actual paid envelope is measurable and all laws are preserved. -/
theorem erase_bracket {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (ν : Measure ℝ) [IsProbabilityMeasure ν] (f : A→ℝ≥0∞)
    (g : A×ℝ→ℝ≥0∞) (h : ∀q,f q.1≤g q) :
    (∫⁻x,f x ∂μ)≤∫⁻q,g q ∂(μ.prod ν) := by
  calc
    _=∫⁻x,f x ∂((μ.prod ν).map Prod.fst) := by rw [measurePreserving_fst.map_eq]
    _≤∫⁻q,f q.1 ∂(μ.prod ν) := lintegral_map_le f measurable_fst.aemeasurable
    _≤_ := lintegral_mono h

#print axioms bill_measurable
#print axioms erase_bracket
end
end ColdStartV13.VisitMeanForcePressureActionOuter
