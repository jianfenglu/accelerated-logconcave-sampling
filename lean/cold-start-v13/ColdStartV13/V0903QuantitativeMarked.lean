import ColdStartV13.VisitTerminalExactMarkedTransport
import ColdStartV13.StandardAxiomAudit
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! A joint observed/old law transports *two* projected marks simultaneously,
including signs and cross correlations, between the flattened entropy-rate
tape and the physical original tape. No coupling of two independently
selected conditional versions is used. -/
namespace ColdStartV13.V0903QuantitativeMarked
open MeasureTheory ProbabilityTheory
open scoped MeasureTheory
noncomputable section
variable {A B Q S X : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace Q] [MeasurableSpace S] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem same (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure B) [IsFiniteMeasure ν]
    (q:A→Q) (s:A→S) (r:B→Q) (t:B→S) (hq:Measurable q) (hs:Measurable s)
    (hr:Measurable r) (ht:Measurable t)
    (hLaw:μ.map (fun a=>(q a,s a))=ν.map (fun b=>(r b,t b)))
    (f g:S→X) (hf:StronglyMeasurable f) (hg:StronglyMeasurable g)
    (if' : Integrable (f ∘ t) ν) (ig' : Integrable (g ∘ t) ν)
    (Ψ : X×X→ℝ) (hΨ : Continuous Ψ) :
    let m := MeasurableSpace.comap q inferInstance
    let n := MeasurableSpace.comap r inferInstance
    (∫a, Ψ (μ[f ∘ s|m] a,μ[g ∘ s|m] a) ∂μ)=∫b, Ψ (ν[f ∘ t|n] b,ν[g ∘ t|n] b) ∂ν := by
  dsimp only
  obtain ⟨F,mF,eF⟩ := (stronglyMeasurable_condExp (f:=f ∘ t) (μ:=ν) (m:=MeasurableSpace.comap r inferInstance)).exists_eq_measurable_comp
  obtain ⟨G,mG,eG⟩ := (stronglyMeasurable_condExp (f:=g ∘ t) (μ:=ν) (m:=MeasurableSpace.comap r inferInstance)).exists_eq_measurable_comp
  have af := VisitTerminalSameMarkedObservation.same μ ν q s r t hq hs hr ht hLaw f F hf mF if' (Filter.EventuallyEq.of_eq eF)
  have ag := VisitTerminalSameMarkedObservation.same μ ν q s r t hq hs hr ht hLaw g G hg mG ig' (Filter.EventuallyEq.of_eq eG)
  have hQ : μ.map q=ν.map r := by
    have e := congrArg (fun P:Measure (Q×S)=>P.map Prod.fst) hLaw
    rwa [Measure.map_map measurable_fst (hq.prodMk hs),Measure.map_map measurable_fst (hr.prodMk ht)] at e
  let φ := fun z:Q=>Ψ (F z,G z)
  have hφ : StronglyMeasurable φ := hΨ.comp_stronglyMeasurable (mF.prodMk mG)
  rw [eF,eG]
  calc
    _ = ∫a, φ (q a) ∂μ := integral_congr_ae (af.and ag |>.mono (fun z hh=>congrArg Ψ (Prod.ext hh.1 hh.2)))
    _ = ∫z,φ z ∂μ.map q := (integral_map hq.aemeasurable hφ.aestronglyMeasurable).symm
    _ = _ := by rw [hQ,integral_map hr.aemeasurable hφ.aestronglyMeasurable];rfl

end
end ColdStartV13.V0903QuantitativeMarked
#assert_standard_axioms ColdStartV13.V0903QuantitativeMarked.same
