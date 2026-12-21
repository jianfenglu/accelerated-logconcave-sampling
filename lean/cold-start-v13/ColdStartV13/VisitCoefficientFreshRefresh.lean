import ColdStartV13.VisitCoefficientSplitArray
/-! Invariance under a genuinely fresh W replacement in the physical
tilted full Gaussian array. Enables averaging the true scalar orbit under
its independent raw Gaussian, without pretending that W is fresh after
fixing the entire retained array. -/
namespace ColdStartV13.VisitCoefficientFreshRefresh
open MeasureTheory ProbabilityTheory Real Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitRankOneGaussian ColdStartV13.WarmArrayLikelihood
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.ComparisonPhysicalDraws
open private map_weighted_pullback from ColdStartV13.WarmArrayLikelihood
open scoped ENNReal
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
def port (j : Fin m) : X→L[ℝ]Y := lift (fun k=>if k=j then 1 else 0)
theorem port_at (j k : Fin m) (x : X) (i : Fin d) : port j x (k,i)=if k=j then x i else 0 := by
  simp only [port,lift_apply]
  split_ifs <;> simp
theorem port_iso (j : Fin m) : (port (d:=d) j).adjoint.comp (port j)=ContinuousLinearMap.id ℝ X := by
  apply lift_isometry
  simp [ite_pow]
theorem port_adj (j : Fin m) : (port (d:=d) j).adjoint=readBlock j := by
  ext y i
  simp only [port,adjoint_apply_coord,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

def refresh (j : Fin m) (w : X) (y : Y) : Y := replaceProjection (port j) w y
theorem refresh_read (j : Fin m) (w : X) (y : Y) : readBlock j (refresh j w y)=w := by
  rw [← port_adj]
  exact read_replacement (port j) (port_iso j) w y
theorem refresh_other (j k : Fin m) (hk : k≠j) (w : X) (y : Y) :
    readBlock k (refresh j w y)=readBlock k y := by
  ext i
  change y (k,i)+port j (w-(port j).adjoint y) (k,i)=y (k,i)
  rw [port_at,ite_eq_right hk,add_zero]
theorem refresh_score (j : Fin m) {e : Fin m→ℝ} (he : e j=0) (β : ℝ) (w : X) (y : Y) :
    normalizedRead β e (refresh j w y)=normalizedRead β e y := by
  change normalizedRead β e (y+port j (w-(port j).adjoint y))=_
  rw [map_add]
  have hport (z : X) : normalizedRead β e (port j z)=0 := by
    ext i
    simp only [normalizedRead,smul_apply,PiLp.smul_apply,smul_eq_mul,adjoint_apply_coord,port_at,
      mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,he,zero_mul,PiLp.zero_apply]
  rw [hport,add_zero]

theorem physical (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ₀ : 0<β)
    (hβ : β^2<1) (e : Fin m→ℝ) (he : (∑ k,e k^2)=β^2) (j : Fin m) (hj : e j=0) :
    let L := (sourceRetainedJoint μ (axis β e) β).fst
    ((stdGaussian X).prod L).map (fun z=>refresh j z.1 z.2)=L := by
  intro L
  let f := fun z : X×Y=>refresh j z.1 z.2
  let D := fun y : Y=>ENNReal.ofReal (exp (ell μ β (normalizedRead β e y)))
  have hD : Measurable D :=
    (continuous_exp.comp ((ell_contDiff μ hβ).continuous.comp (normalizedRead β e).continuous)).measurable.ennreal_ofReal
  have hf : Measurable f := by unfold f refresh replaceProjection;fun_prop
  have hEq : D ∘ f=D ∘ Prod.snd := by funext z;simp only [Function.comp_apply,D,f,refresh_score j hj]
  change ((stdGaussian X).prod (sourceRetainedJoint μ (axis β e) β).fst).map f=(sourceRetainedJoint μ (axis β e) β).fst
  rw [law_density μ hβ₀ hβ e he]
  change ((stdGaussian X).prod ((stdGaussian Y).withDensity D)).map f=(stdGaussian Y).withDensity D
  rw [prod_withDensity_right hD]
  change (((stdGaussian X).prod (stdGaussian Y)).withDensity (D ∘ Prod.snd)).map f=_
  rw [←hEq,map_weighted_pullback _ hf hD,show ((stdGaussian X).prod (stdGaussian Y)).map f=stdGaussian Y from
    replaceProjection_stdLaw (port j) (port_iso j)]

theorem expectation (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ₀ : 0<β)
    (hβ : β^2<1) (e : Fin m→ℝ) (he : (∑ k,e k^2)=β^2) (j : Fin m) (hj : e j=0)
    (G : Y→ℝ≥0∞) (hG : Measurable G) :
    let L := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,G y ∂L) = ∫⁻ y,∫⁻ w,G (refresh j w y) ∂stdGaussian X ∂L := by
  intro L
  let f := fun z : X×Y=>refresh j z.1 z.2
  have hf : Measurable f := by unfold f refresh replaceProjection;fun_prop
  have hm : ((stdGaussian X).prod L).map f=L := physical μ hβ₀ hβ e he j hj
  calc
    _ = ∫⁻ y,G y ∂((stdGaussian X).prod L).map f := by rw [hm]
    _ = ∫⁻ z,G (f z) ∂(stdGaussian X).prod L := lintegral_map hG hf
    _ = _ := lintegral_prod_symm _ (hG.comp hf).aemeasurable
end
end ColdStartV13.VisitCoefficientFreshRefresh
#print axioms ColdStartV13.VisitCoefficientFreshRefresh.expectation
