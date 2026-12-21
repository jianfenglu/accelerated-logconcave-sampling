import ColdStartV13.VisitGaussianOffTreeReferenceIH
import ColdStartV13.VisitGaussianOffTreeSubTape

namespace ColdStartV13.VisitGaussianOffTreeRefSubProduct
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeFiniteReplay
open ColdStartV13.VisitGaussianOffTreeReferenceMass ColdStartV13.VisitGaussianOffTreeAuxRequests
open ColdStartV13.VisitGaussianOffTreeTapePull ColdStartV13.VisitGaussianOffTreeSubTape
open MeasureTheory ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

private theorem pull {H X Y F : Type*} [MeasurableSpace H] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace F] (μ : Measure X) (μ' : Measure Y)
    (ν : Measure F) (r : X→Y) (hr : MeasurePreserving r μ μ')
    (g : H×Y→F) (hg : Measurable g) (hLaw : ∀ h,μ'.map (fun a=>g (h,a))=ν) :
    Measurable (fun w : H×X=>g (w.1,r w.2)) ∧
      ∀ h,μ.map (fun a=>g (h,r a))=ν := by
  refine ⟨hg.comp (measurable_fst.prodMk (hr.measurable.comp measurable_snd)),?_⟩
  intro h
  let f := fun a : Y=>g (h,a)
  have hf : Measurable f := hg.comp (measurable_const.prodMk measurable_id)
  change μ.map (f ∘ r)=ν
  have hComp : (μ.map r).map f=μ.map (f ∘ r) := Measure.map_map hf hr.measurable
  exact hComp.symm.trans ((congrArg (fun q : Measure Y=>q.map f) hr.map_eq).trans (hLaw h))

attribute [local irreducible] VisitGaussianOffTreeFiniteReplay.centered VisitGaussianOffTreeSubTape.refRead

/-- Pull a literal reference-return law to its own indexed native
sub-cylinder, retaining the actual entering history in the reader.
The same exact operation is used at auxiliary and physical parents. -/
theorem actual {H : Type*} [MeasurableSpace H] (C : Data d) (B : ClockBank d)
    (k : ℕ) (cfg cfg' : Config C.p d) (j : Ref cfg)
    (hj : referCfg cfg (rowAt cfg j).1=some cfg') (s : H→State C.p d)
    (hs : Measurable (fun p : H×(Slot C k cfg'→E)=>centered C B k cfg' (s p.1) p.2))
    (ν : Measure E)
    (hLaw : ∀ h,(Measure.pi (fun _ : Slot C k cfg'=>γ)).map
      (centered C B k cfg' (s h))=ν) :
    let f := fun p : H×(KR C k cfg j→E)=>
      centered C B k cfg' (s p.1) (refRead C k cfg cfg' j hj p.2)
    Measurable f ∧ ∀ h,(Measure.pi (fun _ : KR C k cfg j=>γ)).map (fun a=>f (h,a))=ν := by
  intro f
  exact pull (Measure.pi fun _ : KR C k cfg j=>γ) (Measure.pi fun _ : Slot C k cfg'=>γ)
    ν (refRead C k cfg cfg' j hj) (ref_measure C k cfg cfg' j hj)
    (fun p : H×(Slot C k cfg'→E)=>centered C B k cfg' (s p.1) p.2) hs hLaw
end
end ColdStartV13.VisitGaussianOffTreeRefSubProduct
#print axioms ColdStartV13.VisitGaussianOffTreeRefSubProduct.actual
