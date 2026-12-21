import ColdStartV13.V0903SampledOU
import ColdStartV13.VisitObservedPhaseWhite

namespace ColdStartV13.V0903EndpointNoise
open MeasureTheory ProbabilityTheory
open ColdStartV13.ComparisonMomentStep (noisyPhase physicalNoises)
open ColdStartV13.VisitObservedPhaseWhite (observeMomentum momentumObservedLaw)
open ColdStartV13.V0903SampledOU (draw)
open ColdStartV13.V0903OUFibre (observe)
noncomputable section
variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A]

/-- At zero refresh the second unused noise integrates out. -/
theorem zero (P : Measure (E×E)) [IsProbabilityMeasure P] (b : ℝ) :
    noisyPhase P b 0=(P.prod (stdGaussian E)).map (fun z=>(z.1.1+b • z.2,z.1.2)) := by
  let γ := stdGaussian E
  let k : (E×E)×E→E×E := fun z=>(z.1.1+b • z.2,z.1.2)
  let l := Prod.map (id : E×E→E×E) (Prod.fst : E×E→E)
  have mk : Measurable k := (measurable_fst.fst.add (measurable_snd.const_smul b)).prodMk measurable_fst.snd
  have ml : Measurable l := measurable_id.prodMap measurable_fst
  have eq : physicalNoises (E:=E) b 0=k ∘ l := by
    funext z; simp [physicalNoises,k,l]
  unfold noisyPhase
  rw [eq,←Measure.map_map mk ml]
  congr 1
  have lm := (Measure.map_prod_map P (γ.prod γ) measurable_id measurable_fst).symm
  simpa only [Measure.map_id,Measure.map_fst_prod,measure_univ,one_smul] using lm

/-- The position heat precedes momentum observation on exactly the supplied
pre-noise phase. The incoming and observed momenta use the original read x. -/
theorem actual (μ : Measure A) [IsProbabilityMeasure μ] (π : A→E×E) (hπ : Measurable π)
    (b β : ℝ) :
    let γ := stdGaussian E
    let B := μ.prod γ
    let P := μ.map π
    draw B (fun z=>(π z.1).1+b • z.2) (fun z=>(π z.1).2) β =
      momentumObservedLaw (noisyPhase P b 0) β (Real.sqrt (1-β^2)) := by
  intro γ B P
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  let k : (E×E)×E→E×E := fun z=>(z.1.1+b • z.2,z.1.2)
  let f : A×E→E×E := k ∘ Prod.map π id
  have mk : Measurable k := (measurable_fst.fst.add (measurable_snd.const_smul b)).prodMk measurable_fst.snd
  have mp : Measurable (Prod.map π (id : E→E)) := hπ.prodMap measurable_id
  have mf : Measurable f := mk.comp mp
  have pres : noisyPhase P b 0=B.map f := by
    rw [zero,show P.prod γ=B.map (Prod.map π id) from by
      simpa only [Measure.map_id] using Measure.map_prod_map μ γ hπ measurable_id]
    exact Measure.map_map mk mp
  have mO : Measurable (observeMomentum (E:=E) β (Real.sqrt (1-β^2))) := by unfold observeMomentum; fun_prop
  rw [pres,momentumObservedLaw,show (B.map f).prod γ=(B.prod γ).map (Prod.map f id) from by
    simpa only [Measure.map_id] using Measure.map_prod_map B γ mf measurable_id,
    Measure.map_map mO (mf.prodMap measurable_id)]
  rfl

end
end ColdStartV13.V0903EndpointNoise
#print axioms ColdStartV13.V0903EndpointNoise.actual
