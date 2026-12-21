import ColdStartV13.VisitGaussianV0704Step82DecoderJointInputs

namespace ColdStartV13.VisitGaussianV0704Step88RawDecoderCylinder
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitGaussianV0704Step09Chronology (A)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse (CArray)
open ColdStartV13.VisitGaussianV0704Step76DecoderUnmix (keep)
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

abbrev baseTag (p t : ℕ) {m : ℕ} (j : Fin m×Fin d) : Address d :=
  Sum.inr (⟨p,VectorTag.physicalBase t j.1.val⟩,j.2)

private theorem base_injective (p t m : ℕ) : Function.Injective (baseTag (d:=d) p t (m:=m)) := by
  intro i j h
  have h' := Sum.inr.inj h
  have ht : VectorTag.physicalBase (p:=p) t i.1.val=VectorTag.physicalBase t j.1.val :=
    eq_of_heq ((Sigma.mk.inj_iff (β:=fun p=>VectorTag p)).mp (congrArg Prod.fst h')).2
  exact Prod.ext (Fin.ext (VectorTag.physicalBase.inj ht).2) (congrArg (fun q : VectorAddress × Fin d=>q.2) h')

/-- The original raw finite base array together with any disjoint
selected scalar-cylinder tags (including original decoder smoothing).
The address constraint is exact tag disjointness, not declared
independence of computed comparison quantities. -/
theorem raw (p t m : ℕ) {I : Type*} [Fintype I] (tag : I→Address d)
    (hTag : Function.Injective tag)
    (hSep : ∀ (j : Fin m×Fin d) i,baseTag p t j≠tag i) :
    HasLaw (fun w : Realization d=>(indexedArray p t m w,fun i=>w (tag i)))
      ((stdGaussian (ArraySpace m d)).prod (Measure.pi (fun _ : I=>gaussianReal 0 1))) (baseMeasure d) := by
  let K:=Fin m×Fin d
  let f : K⊕I→Address d:=Sum.elim (baseTag p t) tag
  have hf : Function.Injective f := by
    intro i j h
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (base_injective (d:=d) p t m h)
    · exact False.elim (hSep i j h)
    · exact False.elim (hSep j i h.symm)
    · exact congrArg Sum.inr (hTag h)
  let γK := Measure.pi (fun _ : K=>gaussianReal 0 1)
  let γI := Measure.pi (fun _ : I=>gaussianReal 0 1)
  let sp := MeasurableEquiv.sumPiEquivProdPi (fun _ : K⊕I=>ℝ)
  have HS : MeasurePreserving sp (Measure.pi (fun _ : K⊕I=>gaussianReal 0 1)) (γK.prod γI) :=
    measurePreserving_sumPiEquivProdPi _
  have HV : MeasurePreserving (toLp 2 : (K→ℝ)→ArraySpace m d) γK (stdGaussian (ArraySpace m d)) :=
    ⟨(by fun_prop),map_pi_eq_stdGaussian⟩
  exact ((HV.prod (MeasurePreserving.id γI)).comp HS).hasLaw.comp (indexed_cylinder_gaussian f hf)

/-- Restore original unconditioned array with all selected native
private coordinates left pointwise unchanged. -/
theorem actual (C : Data d) (t : ℕ) (g₁ g₂ : ℝ) {I : Type*} [Fintype I] (tag : I→Address d)
    (hTag : Function.Injective tag)
    (hSep : ∀ (j : Fin (actualCount C.p (C.k/2))×Fin d) i,baseTag C.p t j≠tag i) :
    HasLaw (fun w : E×Realization d=>(CArray C w.1 t g₁ g₂ w.2,fun i=>w.2 (tag i)))
      ((stdGaussian (A C)).prod (Measure.pi (fun _ : I=>gaussianReal 0 1)))
      ((stdGaussian E).prod (baseMeasure d)) := by
  let m:=actualCount C.p (C.k/2)
  let J := lift (d:=d) (actualDirection C.p (C.k/2) g₁ g₂)
  let f := fun w : Realization d=>(indexedArray C.p t m w,fun i=>w (tag i))
  have hm : Measurable f :=
    (VisitGaussianV0704Step82DecoderJointInputs.indexed_measurable C.p t m).prodMk
      (measurable_pi_iff.mpr (fun _=>measurable_pi_apply _))
  have hJ := lift_isometry (d:=d) _ (actualDirection_unit_sum C.p1 (C.k/2) g₁ g₂)
  exact keep (baseMeasure d) (Measure.pi (fun _ : I=>gaussianReal 0 1)) J hJ f hm
    (raw C.p t m tag hTag hSep)

end
end ColdStartV13.VisitGaussianV0704Step88RawDecoderCylinder
#print axioms ColdStartV13.VisitGaussianV0704Step88RawDecoderCylinder.raw
#print axioms ColdStartV13.VisitGaussianV0704Step88RawDecoderCylinder.actual
