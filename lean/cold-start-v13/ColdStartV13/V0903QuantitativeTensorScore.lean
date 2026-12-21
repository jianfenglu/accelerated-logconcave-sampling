import ColdStartV13.VisitComplementDensity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import ColdStartV13.StandardAxiomAudit

/-! Tensoring the selected native likelihood with the actual independent
fresh Gaussian and rotating the padded axes creates no new transverse
score. The statement holds in unequal and zero dimensions as well. -/
namespace ColdStartV13.V0903QuantitativeTensorScore
open Real WithLp ContinuousLinearMap
open VisitComplementDensity (stdDensity)
noncomputable section
variable {A B E : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def old (U : B≃ₗᵢ[ℝ]WithLp 2 (A×E)) : B→L[ℝ]A :=
  (WithLp.fstL 2 ℝ A E).comp U.toContinuousLinearEquiv.toContinuousLinearMap

theorem exact_score (U : B≃ₗᵢ[ℝ]WithLp 2 (A×E)) (f : A→ℝ)
    (hf : Differentiable ℝ f) (pf : ∀w,0<f w) (c : ℝ) (hc : 0<c) (x : B) :
    let g := fun w=>c*f (old U w)*stdDensity ((U w).ofLp.2)
    fderiv ℝ (fun w=>log (g w)+(1/2)*‖w‖^2) x=
      (fderiv ℝ (fun y=>log (f y)+(1/2)*‖y‖^2) (old U x)).comp (old U) := by
  intro g
  let c₀ := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
  have hc₀ : 0<c₀ := by dsimp [c₀];positivity
  let r := fun y=>log (f y)+(1/2)*‖y‖^2
  have h : (fun w=>log (g w)+(1/2)*‖w‖^2)=(fun w=>r (old U w)+(log c+log c₀)) := by
    funext w
    have hn : ‖w‖^2=‖old U w‖^2+‖(U w).ofLp.2‖^2 := by
      rw [←U.norm_map w,←real_inner_self_eq_norm_sq (x:=U w),
        WithLp.prod_inner_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq];rfl
    dsimp only [g,r]
    rw [show stdDensity ((U w).ofLp.2)=c₀*exp (-‖(U w).ofLp.2‖^2/2) from rfl,
      log_mul (mul_pos hc (pf _)).ne' (mul_pos hc₀ (exp_pos _)).ne',log_mul hc.ne' (pf _).ne',
      log_mul hc₀.ne' (exp_pos _).ne',log_exp,hn]
    ring
  have hd : Differentiable ℝ r :=
    (hf.log (fun y=>(pf y).ne')).add (((contDiff_norm_sq ℝ (n:=1)).differentiable one_ne_zero).const_mul _)
  rw [h,fderiv_add_const]
  exact ((hd (old U x)).hasFDerivAt.comp x (old U).hasFDerivAt).fderiv

theorem residual (U : B≃ₗᵢ[ℝ]WithLp 2 (A×E)) (f : A→ℝ)
    (hf : Differentiable ℝ f) (pf : ∀w,0<f w) (c : ℝ) (hc : 0<c) (x : B) (z : A) :
    let g := fun w=>c*f (old U w)*stdDensity ((U w).ofLp.2)
    let v := U.symm (toLp 2 (z,(0:E)))
    ‖fderiv ℝ (fun w=>log (g w)+(1/2)*‖w‖^2) x-innerSL ℝ v‖≤
      ‖fderiv ℝ (fun y=>log (f y)+(1/2)*‖y‖^2) (old U x)-innerSL ℝ z‖ := by
  intro g v
  have e : innerSL ℝ v=(innerSL ℝ z).comp (old U) := by
    ext1 w
    change inner ℝ v w=inner ℝ z (old U w)
    rw [←U.inner_map_map v w,show U v=toLp 2 (z,(0:E)) from U.apply_symm_apply _,WithLp.prod_inner_apply]
    simp [old]
  rw [exact_score U f hf pf c hc x,e,←sub_comp]
  apply (opNorm_comp_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact (old U).opNorm_le_bound zero_le_one (fun w=>by
    change ‖(U w).ofLp.1‖≤1*‖w‖
    rw [one_mul,←U.norm_map w]
    exact WithLp.norm_fst_le A (U w))

end
end ColdStartV13.V0903QuantitativeTensorScore
#assert_standard_axioms ColdStartV13.V0903QuantitativeTensorScore.exact_score
#assert_standard_axioms ColdStartV13.V0903QuantitativeTensorScore.residual
