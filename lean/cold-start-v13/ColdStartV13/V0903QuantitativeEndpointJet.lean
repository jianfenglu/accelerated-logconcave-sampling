import ColdStartV13.VisitComplementDensity
import ColdStartV13.StandardAxiomAudit

/-! Removing the Gaussian weights of the observed position/momentum law
in the two coordinate tangents. A rescaling of the *position* reference
does not alter the momentum derivative. -/
namespace ColdStartV13.V0903QuantitativeEndpointJet
open Real InnerProductSpace ContinuousLinearMap
open VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos pairDensity)
open RelativeDeBruijn (logRatio)
noncomputable section
variable {X:Type*}[NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X]
local notation "M" => X×X

def ratio (a:M→ℝ)(z:M):=a z/(stdDensity z.1*stdDensity z.2)

omit [FiniteDimensional ℝ X] in
theorem positive (a:M→ℝ)(pa:∀z,0<a z)(z:M):0<ratio a z:=
  div_pos (pa z) (mul_pos (stdDensity_pos _) (stdDensity_pos _))

omit [FiniteDimensional ℝ X] in
theorem differentiable (a:M→ℝ)(da:Differentiable ℝ a):Differentiable ℝ (ratio a):=by
  have df:Differentiable ℝ (stdDensity (E:=X)):=stdDensity_contDiff.differentiable (by norm_num)
  have hl:Differentiable ℝ (fun y:M=>stdDensity y.1):=df.comp (fst ℝ X X).differentiable
  have hr:Differentiable ℝ (fun y:M=>stdDensity y.2):=df.comp (snd ℝ X X).differentiable
  have denom:Differentiable ℝ (fun z:M=>stdDensity z.1*stdDensity z.2):=hl.mul hr
  have keep:=da.mul (denom.inv (fun z=>(mul_pos (stdDensity_pos z.1) (stdDensity_pos z.2)).ne'))
  change Differentiable ℝ (fun z:M=>a z/(stdDensity z.1*stdDensity z.2))
  simpa only [div_eq_mul_inv,Pi.mul_def,Pi.inv_def] using keep

omit [FiniteDimensional ℝ X] in
theorem actual (a:M→ℝ)(da:Differentiable ℝ a)(pa:∀z,0<a z)
    (V:X→ℝ)(dV:Differentiable ℝ V)(r:X→ℝ)(rV:∀x,r x=exp (-V x))(z:M)(q:X):
    let L:=logRatio a (pairDensity (E:=X) r)
    fderiv ℝ L z (q,0)=fderiv ℝ (log ∘ a) z (q,0)+fderiv ℝ V z.1 q ∧
      fderiv ℝ L z (0,q)=fderiv ℝ (fun y=>log (ratio a (z.1,y))) z.2 q:=by
  intro L
  let γ:=fun y:X=>log (stdDensity y)
  let A:=log ∘ a
  let F:=fst ℝ X X
  let G:=snd ℝ X X
  have ax:Differentiable ℝ A:=da.log (fun z=>(pa z).ne')
  have gy:Differentiable ℝ γ:=(stdDensity_contDiff.log (fun y:X=>(stdDensity_pos y).ne')).differentiable (by norm_num)
  have d₀:HasFDerivAt A (fderiv ℝ A z) z:=(ax z).hasFDerivAt
  have d₁:=((dV z.1).hasFDerivAt.comp z F.hasFDerivAt)
  have d₂:=((gy z.2).hasFDerivAt.comp z G.hasFDerivAt)
  have e:L=(A+(V ∘ F))-(γ ∘ G):=by
    funext w
    change log (a w)-log (r w.1*stdDensity w.2)=(A w+V w.1)-γ w.2
    rw [rV,log_mul (exp_pos _).ne' (stdDensity_pos _).ne',log_exp]
    dsimp only [A,γ,Function.comp_apply]
    ring
  have dL:fderiv ℝ ((A+(V ∘ F))-(γ ∘ G)) z=
      (fderiv ℝ A z+(fderiv ℝ V z.1).comp F)-(fderiv ℝ γ z.2).comp G:=((d₀.add d₁).sub d₂).fderiv
  have e₂:(fun y:X=>log (ratio a (z.1,y)))=
      ((fun y=>A (z.1,y))-(fun _:X=>γ z.1))-γ:=by
    funext y
    simp only [ratio,log_div (pa _).ne' (mul_pos (stdDensity_pos _) (stdDensity_pos _)).ne',
      log_mul (stdDensity_pos _).ne' (stdDensity_pos _).ne',Pi.sub_apply,A,γ,Function.comp_apply]
    ring
  have d₂':=(d₀.comp z.2 (hasFDerivAt_prodMk_right (𝕜:=ℝ) z.1 z.2)).sub_const (γ z.1)
  have dd:fderiv ℝ (((fun y=>A (z.1,y))-(fun _:X=>γ z.1))-γ) z.2=
      (fderiv ℝ A z).comp (inr ℝ X X)-fderiv ℝ γ z.2:=(d₂'.sub (gy z.2).hasFDerivAt).fderiv
  constructor
  · rw [e,dL]
    change (fderiv ℝ A z (q,0)+fderiv ℝ V z.1 q)-fderiv ℝ γ z.2 0=_
    rw [map_zero,sub_zero]
  · rw [e,dL,e₂,dd]
    change (fderiv ℝ A z (0,q)+fderiv ℝ V z.1 0)-fderiv ℝ γ z.2 q=fderiv ℝ A z (0,q)-fderiv ℝ γ z.2 q
    rw [map_zero,add_zero]
end
end ColdStartV13.V0903QuantitativeEndpointJet
#assert_standard_axioms ColdStartV13.V0903QuantitativeEndpointJet.actual
