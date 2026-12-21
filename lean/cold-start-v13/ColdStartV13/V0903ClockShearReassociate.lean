import ColdStartV13.VisitJointPhaseDensityPullback
import ColdStartV13.VisitFiniteGaussianProjection
import ColdStartV13.StandardAxiomAudit

/-! Convert the genuinely left-associated normalized Haar density of
the physical PDE to the right-associated law of the shear score.
The reassociation has norm one, so the observed tail and slope
constants are unchanged. -/
namespace ColdStartV13.V0903ClockShearReassociate
open MeasureTheory Real ContinuousLinearMap
open RelativeDeBruijn (densityLaw)
open VisitFiniteGaussianProjection (TameRatio)
noncomputable section
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X] 
local notation "B" => (X×X)×X
local notation "A" => X×(X×X)

def right : B≃ₗᵢ[ℝ] A:=LinearIsometryEquiv.prodAssoc ℝ X X X

theorem slope (f:B→ℝ)(df:Differentiable ℝ f){K:ℝ}(r:ℕ)
    (b:∀x,‖fderiv ℝ f x‖≤K*(1+‖x‖)^r)(z:A):
    ‖fderiv ℝ (f ∘ right.symm) z‖≤K*(1+‖z‖)^r:=by
  let e:=right (X:=X)
  have h:=((df (e.symm z)).hasFDerivAt.comp z e.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv
  change ‖fderiv ℝ (f ∘ e.symm) z‖≤_
  rw [h]
  apply ((fderiv ℝ f (e.symm z)).opNorm_comp_le _).trans
  calc
    _ ≤ ‖fderiv ℝ f (e.symm z)‖*1:=mul_le_mul_of_nonneg_left e.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)
    _ ≤ _:=by simpa only [mul_one,e.symm.norm_map] using b (e.symm z)

theorem tame (f:B→ℝ)(t:TameRatio f 1):TameRatio (f ∘ right.symm) 1:=by
  obtain ⟨cF,U,L,a,b,K,hU,hL,ha,hb,hK,ub,lb,gb⟩:=t
  let e:=right (X:=X)
  refine ⟨cF.comp e.symm.toContinuousLinearEquiv.contDiff,U,L,a,b,K,hU,hL,ha,hb,hK,
    fun z=>?_,fun z=>?_,fun z=>?_⟩
  · simpa only [Function.comp_apply,e.symm.norm_map] using ub (e.symm z)
  · simpa only [Function.comp_apply,e.symm.norm_map] using lb (e.symm z)
  · have h:=((cF.differentiable_one (e.symm z)).hasFDerivAt.comp z e.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv
    change ‖fderiv ℝ (f ∘ e.symm) z‖≤_
    rw [h]
    apply ((fderiv ℝ f (e.symm z)).opNorm_comp_le _).trans
    exact (mul_le_mul_of_nonneg_left e.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)).trans
      (by simpa only [mul_one,e.symm.norm_map,Function.comp_apply] using gb (e.symm z))

theorem law [MeasurableSpace X] (ν:Measure X)[SFinite ν](f:B→ℝ)(mf:Measurable f):
    (densityLaw ((ν.prod ν).prod ν) f).map MeasurableEquiv.prodAssoc=
      densityLaw (ν.prod (ν.prod ν)) (f ∘ right.symm):=by
  let e:=MeasurableEquiv.prodAssoc (α:=X) (β:=X) (γ:=X)
  have qr:(ν.prod (ν.prod ν))=((ν.prod ν).prod ν).map e:=(measurePreserving_prodAssoc ν ν ν).map_eq.symm
  have mg:Measurable (fun z:A=>ENNReal.ofReal (f (e.symm z))):=(mf.comp e.symm.measurable).ennreal_ofReal
  have er:(⇑(right (X:=X)).symm:A→B)=e.symm:=by funext z;rcases z with ⟨x,y,w⟩;rfl
  rw [qr,er]
  unfold densityLaw
  simpa only [Function.comp_def,MeasurableEquiv.symm_apply_apply] using
    VisitJointPhaseDensityPullback.map_density_pullback ((ν.prod ν).prod ν) e.measurable mg
end
end ColdStartV13.V0903ClockShearReassociate
#assert_standard_axioms ColdStartV13.V0903ClockShearReassociate.slope
#assert_standard_axioms ColdStartV13.V0903ClockShearReassociate.tame
#assert_standard_axioms ColdStartV13.V0903ClockShearReassociate.law
