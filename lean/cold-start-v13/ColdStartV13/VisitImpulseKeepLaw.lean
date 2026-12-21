import ColdStartV13.VisitImpulseSourceEntropy
import ColdStartV13.VisitSubarrayCoordinates
import ColdStartV13.VisitCoefficientSourceBochner

namespace ColdStartV13.VisitImpulseKeepLaw
open MeasureTheory ProbabilityTheory ContinuousLinearMap Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitImpulseSourceEntropy
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.RetainedWarmLikelihood
open private map_weighted_pullback from ColdStartV13.WarmArrayLikelihood
open scoped ENNReal
noncomputable section

variable {n m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Z" => ArraySpace n d

theorem keep_std (i : Fin n ↪ Fin m) :
    (stdGaussian Y).map (keep i)=stdGaussian Z := by
  let K := keep (d:=d) i
  have hK : K.adjoint.adjoint.comp K.adjoint=ContinuousLinearMap.id ℝ Z := by
    simpa only [adjoint_adjoint] using (keep_coisometry (d:=d) i)
  simpa only [K,adjoint_adjoint] using projection_stdGaussian K.adjoint hK

/-- The precise observed read only sees the supported retained
coefficient. The spare is not lost if it is one of the selected rows. -/
theorem read_keep (i : Fin n ↪ Fin m) (e : Fin m→ℝ)
    (h0 : ∀ j,j∉Finset.univ.map i→e j=0) :
    (lift (d:=d) e).adjoint=(lift (e ∘ i)).adjoint.comp (keep i) := by
  ext y k
  simp only [comp_apply,adjoint_apply_coord,Function.comp_apply,keep_apply]
  calc
    _ = ∑ j ∈ Finset.univ.map i,e j*y (j,k) := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj=>by rw [h0 j hj,zero_mul])
    _ = _ := Finset.sum_map _ _ _

theorem square_mass (i : Fin n ↪ Fin m) (e : Fin m→ℝ)
    (h0 : ∀ j,j∉Finset.univ.map i→e j=0) :
    (∑ j : Fin n,(e (i j))^2)=∑ j : Fin m,(e j)^2 := by
  calc
    _ = ∑ j ∈ Finset.univ.map i,(e j)^2 := (Finset.sum_map _ _ _).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun j _ hj=>by rw [h0 j hj];norm_num)

theorem replace_keep (i : Fin n ↪ Fin m) (e : Fin m→ℝ)
    (h0 : ∀ j,j∉Finset.univ.map i→e j=0) (p : X) (y : Y) :
    keep i (replaceProjection (lift e) p y)=
      replaceProjection (lift (e ∘ i)) p (keep i y) := by
  unfold replaceProjection
  rw [map_add,read_keep i e h0]
  change keep i y+((keep i).comp (lift e)) (p-(lift (e ∘ i)).adjoint (keep i y))=_
  rw [keep_lift]
  rfl

/-- Actual β=1 rank-one input restricts on the full joint position
law, not just the centred Gaussian complement. -/
theorem unit_keep (P : Measure (X×X)) [IsProbabilityMeasure P]
    (i : Fin n ↪ Fin m) (e : Fin m→ℝ) (h0 : ∀ j,j∉Finset.univ.map i→e j=0) :
    (liftInput P (stdGaussian Y) id (lift e)).map (fun z : X×Y=>(z.1,keep i z.2))=
      liftInput P (stdGaussian Z) id (lift (e ∘ i)) := by
  let S := fun z : (X×X)×Y=>(z.1.1,replaceProjection (lift e) z.1.2 z.2)
  let T := fun z : (X×X)×Z=>(z.1.1,replaceProjection (lift (e ∘ i)) z.1.2 z.2)
  let R := fun z : X×Y=>(z.1,keep i z.2)
  let V := Prod.map (id : X×X→X×X) (keep (d:=d) i)
  have hS : Measurable S := by unfold S replaceProjection;fun_prop
  have hT : Measurable T := by unfold T replaceProjection;fun_prop
  have hR : Measurable R := measurable_fst.prodMk ((keep i).continuous.measurable.comp measurable_snd)
  have hV : Measurable V := measurable_id.prodMap (keep i).continuous.measurable
  have he : R ∘ S=T ∘ V := funext (fun z=>Prod.ext rfl (replace_keep i e h0 z.1.2 z.2))
  change ((P.prod (stdGaussian Y)).map S).map R=(P.prod (stdGaussian Z)).map T
  rw [Measure.map_map hR hS,he,←Measure.map_map hT hV]
  unfold V
  rw [←Measure.map_prod_map _ _ measurable_id (keep i).continuous.measurable,
    Measure.map_id,keep_std]

/-- The finite precision projected score source has exactly the same
native conditional law after Gaussian restriction, including the
spare when selected. The source prior μ is arbitrary. -/
theorem finite_keep (μ : Measure X) [IsProbabilityMeasure μ]
    (i : Fin n ↪ Fin m) (e : Fin m→ℝ) (h0 : ∀ j,j∉Finset.univ.map i→e j=0)
    {β : ℝ} (hb : 0<β) (hβ : β^2<1) (he : ∑ j,(e j)^2=β^2) :
    ((sourceRetainedJoint μ (axis β e) β).fst).map (keep i)=
      (sourceRetainedJoint μ (axis β (e ∘ i)) β).fst := by
  have he' : ∑ j,((e ∘ i) j)^2=β^2 := (square_mass i e h0).trans he
  let R := keep (d:=d) i
  let F := fun z : Z=>ENNReal.ofReal (Real.exp (ell μ β (normalizedRead β (e ∘ i) z)))
  have hF : Measurable F := ((Real.continuous_exp.comp (ell_contDiff μ hβ).continuous).measurable.comp
    (normalizedRead β (e ∘ i)).continuous.measurable).ennreal_ofReal
  have hr (y : Y) : normalizedRead β e y=normalizedRead β (e ∘ i) (R y) := by
    change β⁻¹ • (lift e).adjoint y=β⁻¹ • (lift (e ∘ i)).adjoint (R y)
    rw [read_keep i e h0,comp_apply]
  have hh : (fun z : Y=>ENNReal.ofReal (Real.exp (ell μ β (normalizedRead β e z))))=F ∘ R := by
    funext z
    exact congrArg (fun x : X=>ENNReal.ofReal (Real.exp (ell μ β x))) (hr z)
  rw [law_density μ hb hβ e he,law_density μ hb hβ (e ∘ i) he',hh]
  change ((stdGaussian Y).withDensity (F ∘ R)).map R=(stdGaussian Z).withDensity F
  rw [map_weighted_pullback _ R.continuous.measurable hF,show (stdGaussian Y).map R=stdGaussian Z from keep_std i]

end
end ColdStartV13.VisitImpulseKeepLaw
#print axioms ColdStartV13.VisitImpulseKeepLaw.keep_std
#print axioms ColdStartV13.VisitImpulseKeepLaw.read_keep
#print axioms ColdStartV13.VisitImpulseKeepLaw.square_mass
#print axioms ColdStartV13.VisitImpulseKeepLaw.replace_keep
#print axioms ColdStartV13.VisitImpulseKeepLaw.unit_keep
#print axioms ColdStartV13.VisitImpulseKeepLaw.finite_keep

