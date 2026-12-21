import ColdStartV13.VisitFiniteGaussianLaw
import Mathlib.Probability.ProductMeasure

namespace ColdStartV13.VisitGaussianOffTreeNativeCylinder
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitFiniteGaussianLaw
open MeasureTheory ProbabilityTheory WithLp
noncomputable section

/-- The actual labeled Gaussian source splits into all disjoint sibling
cylinders at once, not just pairwise independence or an equivalent
external sample. The dependent type K j preserves distinct original
requests even when row centers agree numerically. -/
theorem scalar_blocks {d : ℕ} {J : Type*} [Fintype J]
    {K : J→Type*} [∀ j,Fintype (K j)]
    (tag : (j:J)→K j→Address d)
    (hTag : Function.Injective (fun z : Σ j,K j=>tag z.1 z.2)) :
    HasLaw (fun (ω : Realization d) j k=>ω (tag j k))
      (Measure.pi (fun j=>Measure.pi (fun _ : K j=>gaussianReal 0 1))) (baseMeasure d) := by
  let flat := fun (ω : Realization d) (z : Σ j,K j)=>ω (tag z.1 z.2)
  let A := MeasurableEquiv.piCurry (fun (j:J) (_:K j)=>ℝ)
  have h := indexed_cylinder_gaussian (fun z : Σ j,K j=>tag z.1 z.2) hTag
  refine ⟨A.measurable.comp_aemeasurable h.aemeasurable,?_⟩
  change (baseMeasure d).map (A ∘ flat) = _
  rw [←AEMeasurable.map_map_of_aemeasurable A.measurable.aemeasurable h.aemeasurable,h.map_eq]
  simpa only [A,Measure.infinitePi_eq_pi] using
    Measure.infinitePi_map_piCurry (fun (j:J) (_:K j)=>gaussianReal 0 1)

private theorem vector_rows {d : ℕ} {I : Type*} [Fintype I] :
    (Measure.pi (fun _ : I×Fin d=>gaussianReal 0 1)).map
      (fun z i=> toLp 2 (fun j=>z (i,j)) : (I×Fin d→ℝ)→(I→EuclideanSpace ℝ (Fin d))) =
      Measure.pi (fun _ : I=>stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let A := MeasurableEquiv.curry I (Fin d) ℝ
  let F := fun (z : I→Fin d→ℝ) i => (toLp 2 (z i) : EuclideanSpace ℝ (Fin d))
  have hF : Measurable F := by unfold F; fun_prop
  have hA : (Measure.pi (fun _ : I×Fin d=>gaussianReal 0 1)).map A =
      Measure.pi (fun _ : I=>Measure.pi (fun _ : Fin d=>gaussianReal 0 1)) := by
    simpa only [A,Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun (_:I) (_:Fin d)=>gaussianReal 0 1)
  change (Measure.pi (fun _ : I×Fin d=>gaussianReal 0 1)).map (F ∘ A) = _
  rw [←Measure.map_map hF A.measurable,hA,
    Measure.pi_map_pi (fun i=>(by fun_prop :
      Measurable (toLp 2 : (Fin d→ℝ)→EuclideanSpace ℝ (Fin d))).aemeasurable)]
  simp only [map_pi_eq_stdGaussian]

/-- Reading the original vector tags at every actual child address
produces the product of standard Euclidean Gaussian subcylinders. -/
theorem vector_blocks {p d : ℕ} {J : Type*} [Fintype J]
    {K : J→Type*} [∀ j,Fintype (K j)]
    (tag : (j:J)→K j→VectorTag p)
    (hTag : Function.Injective (fun z : Σ j,K j=>tag z.1 z.2)) :
    HasLaw (fun (ω : Realization d) j k=>toLp 2 (readVector ω (tag j k)))
      (Measure.pi (fun j=>Measure.pi (fun _ : K j=>stdGaussian (EuclideanSpace ℝ (Fin d)))))
      (baseMeasure d) := by
  let a := fun j (v : K j × Fin d)=>(Sum.inr (⟨p,tag j v.1⟩,v.2) : Address d)
  have ha : Function.Injective (fun z : Σ j,K j × Fin d=>a z.1 z.2) := by
    rintro ⟨u,ku,su⟩ ⟨v,kv,sv⟩ h
    have b := Sum.inr.inj h
    have hc : tag u ku = tag v kv := eq_of_heq
      ((Sigma.mk.inj_iff (β:=fun p=>VectorTag p)).mp (congrArg Prod.fst b)).2
    have he : (⟨u,ku⟩ : Σ j,K j) = ⟨v,kv⟩ := hTag hc
    have hd := congrArg Prod.snd b
    cases hd
    cases he
    rfl
  have H := scalar_blocks a ha
  let F := fun (z : (j:J)→K j × Fin d→ℝ) j k=>
    (toLp 2 (fun i=>z j (k,i)) : EuclideanSpace ℝ (Fin d))
  have hF : Measurable F := by unfold F; fun_prop
  refine ⟨hF.comp_aemeasurable H.aemeasurable,?_⟩
  change (baseMeasure d).map (F ∘ (fun ω j k=>ω (a j k))) = _
  rw [←AEMeasurable.map_map_of_aemeasurable hF.aemeasurable H.aemeasurable,H.map_eq]
  rw [Measure.pi_map_pi (fun j=>(by fun_prop :
    Measurable (fun z : K j × Fin d→ℝ=>fun k : K j=>toLp 2 (fun i=>z (k,i)))).aemeasurable)]
  exact congrArg Measure.pi (funext fun j=>vector_rows (d:=d) (I:=K j))

/-- The actual physical source uses these literal native tags. Pairwise
disjoint paths/roles of the grouped slots follow from visit_requests
and the child path suffix proof, not from new Gaussian draws. -/
theorem physical {p d : ℕ} {J : Type*} [Fintype J]
    {K : J→Type*} [∀ j,Fintype (K j)] (t : ℕ)
    (request : (j:J)→K j→List (VisitController.Edge p)×VisitController.NoiseRole)
    (h : Function.Injective (fun z : Σ j,K j=>request z.1 z.2)) :
    HasLaw (fun (ω : Realization d) j k=>toLp 2
      ((source ω).step p t |>.fresh (request j k).1 (request j k).2))
      (Measure.pi (fun j=>Measure.pi (fun _ : K j=>stdGaussian (EuclideanSpace ℝ (Fin d)))))
      (baseMeasure d) :=
  vector_blocks (fun j k=>.physicalVisit t (request j k).1 (request j k).2)
    (fun _ _ hh=>h (Prod.ext (VectorTag.physicalVisit.inj hh).2.1 (VectorTag.physicalVisit.inj hh).2.2))
end
end ColdStartV13.VisitGaussianOffTreeNativeCylinder
#print axioms ColdStartV13.VisitGaussianOffTreeNativeCylinder.vector_blocks
#print axioms ColdStartV13.VisitGaussianOffTreeNativeCylinder.physical
