import ColdStartV13.VisitEdropNativeReadDef
import ColdStartV13.VisitEdropNativeChartMeasurable

namespace ColdStartV13.VisitEdropActualPreNoiseMeasurable
open ContinuousLinearMap MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitOuterArithmetic
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitEdropActualNoiseColumn ColdStartV13.VisitEdropActualPreNoisePoint
noncomputable section

/-- Borel algebra for three explicitly typed component reads. -/
private theorem read_measurable {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    [Add E] [Sub E] [SMul ℝ E] [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {f u v : S→E} (hf : Measurable f) (hu : Measurable u) (hv : Measurable v) (b : ℝ) :
    Measurable (fun y : S=>(f y+b • u y-(1/2:ℝ) • v y,u y)) :=
  ((hf.add (hu.const_smul b)).sub (hv.const_smul (1/2:ℝ))).prodMk hu

/-- The true Φ⁰ output and original Q-read are measurable. -/
theorem actual {h d : ℕ} (C : Data d) (hh : h≤C.k) (g₁ g₂ : ℝ)
    (μ : Measure (State d (M C.p h))) [IsProbabilityMeasure μ] (hμ : HasMoment μ) :
    Measurable (nativeRead C.frame g₁ g₂ : State d (M C.p h)→Space d×Space d) := by
  let J := lift (d:=d) (basis (slot (p:=C.p) (h:=h) none))
  let Q := lift (d:=d) (nativeAxis C.p h g₁ g₂)
  let T : State d (M C.p h)→State d (M C.p h) :=
    VisitImpulseNativeExactHead.formula C.frame J ∘ VisitImpulseNativeExactLocal.formula C.frame g₁ g₂
  have hT : Measurable T := chart C hh g₁ g₂ μ hμ
  let u : State d (M C.p h)→Space d := fun y=>Q.adjoint (T y).2
  let v : State d (M C.p h)→Space d := fun y=>J.adjoint (T y).2
  have hu : Measurable u :=
    Q.adjoint.continuous.measurable.comp (measurable_snd.comp hT)
  have hv : Measurable v :=
    J.adjoint.continuous.measurable.comp (measurable_snd.comp hT)
  have hpos : Measurable (fun y : State d (M C.p h)=>(T y).1) := measurable_fst.comp hT
  unfold nativeRead
  exact read_measurable hpos hu hv (sampleLength (1/16) g₁ g₂ / 2)

end
end ColdStartV13.VisitEdropActualPreNoiseMeasurable
#print axioms ColdStartV13.VisitEdropActualPreNoiseMeasurable.actual
