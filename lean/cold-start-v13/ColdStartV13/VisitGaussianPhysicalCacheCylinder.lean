import ColdStartV13.VisitArrayConditioning
import ColdStartV13.VisitNoisePathTrace

namespace ColdStartV13.VisitGaussianPhysicalCacheCylinder
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitController
open MeasureTheory ProbabilityTheory WithLp
noncomputable section

/-- The already revealed original cache comes from physicalBase tags.
The executor's private scalar packet reads come from the disjoint
physicalVisit tags. Both are read on one actual Realization. There
is no independence assumption on the conditioned cache itself. -/
theorem actual {p d : ℕ} {I : Type*} [Fintype I] (H t : ℕ) (g₁ g₂ : ℝ) (P : Vec d)
    (request : I→((List (Edge p)×NoiseRole)×Fin d))
    (hr : Function.Injective request) :
    let J:=lift (d:=d) (actualDirection p H g₁ g₂)
    HasLaw (fun ω : Realization d=>
      (conditionedPhysicalArray p H t g₁ g₂ P ω,
        fun i=>((source ω).step p t).fresh (request i).1.1 (request i).1.2 (request i).2))
      (((stdGaussian (ArraySpace (actualCount p H) d)).map (replaceProjection J (toLp 2 P))).prod
        (Measure.pi fun _ : I=>gaussianReal 0 1)) (baseMeasure d) := by
  intro J
  let K := Fin (actualCount p H) × Fin d
  let tag0 : K→Address d := fun j=>.inr (⟨p,VectorTag.physicalBase t j.1.val⟩,j.2)
  let tag1 : I→Address d := physicalRequestedAddress t ∘ request
  let tag : K⊕I→Address d := Sum.elim tag0 tag1
  have h0 : Function.Injective tag0 := by
    intro x y h
    have h' := Sum.inr.inj h
    have ht : VectorTag.physicalBase (p:=p) t x.1.val=VectorTag.physicalBase t y.1.val :=
      eq_of_heq ((Sigma.mk.inj_iff (β:=fun p=>VectorTag p)).mp (congrArg Prod.fst h')).2
    have hFin : x.2=y.2 := congrArg (fun q : VectorAddress×Fin d=>q.2) h'
    exact Prod.ext (Fin.ext (VectorTag.physicalBase.inj ht).2) hFin
  have h01 (x : K) (i : I) : tag0 x≠tag1 i := by
    intro h
    have he := congrArg Prod.fst (Sum.inr.inj h)
    have ht : VectorTag.physicalBase (p:=p) t x.1.val =
        VectorTag.physicalVisit t (request i).1.1 (request i).1.2 :=
      eq_of_heq ((Sigma.mk.inj_iff (β:=fun p=>VectorTag p)).mp he).2
    cases ht
  have hTag : Function.Injective tag := by
    intro a b h
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (h0 h)
      | inr i => exact False.elim (h01 x i h)
    | inr i =>
      cases b with
      | inl x => exact False.elim (h01 x i h.symm)
      | inr j => exact congrArg Sum.inr (hr (physicalRequestedAddress_injective t h))
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : K⊕I=>ℝ)
  have hLaw := (measurePreserving_sumPiEquivProdPi (fun _ : K⊕I=>gaussianReal 0 1)).hasLaw.comp
    (indexed_cylinder_gaussian tag hTag)
  let f : (K→ℝ)→ArraySpace (actualCount p H) d := fun z=>replaceProjection J (toLp 2 P) (toLp 2 z)
  have hm : Measurable f := by unfold f replaceProjection;fun_prop
  let mK : Measure (K→ℝ) := Measure.pi (fun _ : K=>gaussianReal 0 1)
  let mI : Measure (I→ℝ) := Measure.pi (fun _ : I=>gaussianReal 0 1)
  let ρ := (stdGaussian (ArraySpace (actualCount p H) d)).map (replaceProjection J (toLp 2 P))
  have hF : mK.map f=ρ := by
    have ht : Measurable (toLp 2 : (K→ℝ)→ArraySpace (actualCount p H) d) := by fun_prop
    have hP : Measurable (replaceProjection J (toLp 2 P)) := by unfold replaceProjection;fun_prop
    have hT : mK.map (toLp 2)=stdGaussian (ArraySpace (actualCount p H) d) :=
      map_pi_eq_stdGaussian
    have hComp : (mK.map (toLp 2)).map (replaceProjection J (toLp 2 P))=mK.map f :=
      Measure.map_map hP ht
    exact hComp.symm.trans (congrArg (fun q : Measure (ArraySpace (actualCount p H) d)=>
      q.map (replaceProjection J (toLp 2 P))) hT)
  let z := fun ω : Realization d=>e (fun i=>ω (tag i))
  let F := Prod.map f (id : (I→ℝ)→(I→ℝ))
  have hInput : HasLaw z (mK.prod mI) (baseMeasure d) := hLaw
  have hMap : Measurable F := hm.prodMap measurable_id
  refine ⟨hMap.comp_aemeasurable hInput.aemeasurable,?_⟩
  change (baseMeasure d).map (F ∘ z)=ρ.prod mI
  have hComp : ((baseMeasure d).map z).map F=(baseMeasure d).map (F ∘ z) :=
    AEMeasurable.map_map_of_aemeasurable hMap.aemeasurable hInput.aemeasurable
  have hProd : (mK.prod mI).map F=(mK.map f).prod mI := by
    rw [←Measure.map_prod_map mK mI hm measurable_id,Measure.map_id]
  exact hComp.symm.trans
    ((congrArg (fun q : Measure ((K→ℝ)×(I→ℝ))=>q.map F) hInput.map_eq).trans
      (hProd.trans (congrArg (fun q : Measure (ArraySpace (actualCount p H) d)=>q.prod mI) hF)))
end
end ColdStartV13.VisitGaussianPhysicalCacheCylinder
#print axioms ColdStartV13.VisitGaussianPhysicalCacheCylinder.actual
