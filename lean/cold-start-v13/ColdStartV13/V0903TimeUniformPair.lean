import ColdStartV13.V0903TimeFubiniPair
import ColdStartV13.V0903TimeScoreCoordinates
namespace ColdStartV13.V0903TimeUniformPair
open MeasureTheory Real ContinuousLinearMap
open V0903TimeScoreCoordinates (Domain mark continuous_mark)
open RelativeDeBruijn (densityLaw logRatio)
open VisitArrayConditioning (Space)
open scoped ENNReal
noncomputable section
variable {Z U V:Type*}[MeasurableSpace Z][NormedAddCommGroup U][NormedSpace ℝ U][MeasurableSpace U][BorelSpace U]
    [NormedAddCommGroup V][NormedSpace ℝ V][MeasurableSpace V][BorelSpace V] {d:ℕ}
local notation "X" => Space d

/-- A rough finite Fubini bound for the *difference of the signed
normalized pairs*. The actual quantitative terminal bill never uses
the numerical value of this rough bound. -/
theorem actual (P:Measure Z)[IsProbabilityMeasure P](T:Z→U)(mt:Measurable T)(A:U→L[ℝ]V)
    (ν:Measure U)(τ:Measure V)(F g:U→ℝ)(F' q:V→ℝ)(Y N O:X→L[ℝ]U)(Y' O':X→L[ℝ]V)(c:ℝ)
    (l₀:P.map T=densityLaw ν F)(d₀:Domain («X»:=X) ν F g)(l₁:P.map (A ∘ T)=densityLaw τ F')(d₁:Domain («X»:=X) τ F' q)
    {B R β:ℝ}(b:0≤B)(hb:(1/2:ℝ)≤β):
    let u:=mark (logRatio F g) Y
    let n:=mark (logRatio F g) N
    let w:=mark (logRatio F g) O
    let x:=mark (logRatio F' q) Y'
    let v:=mark (logRatio F' q) O'
    (∫⁻y,ENNReal.ofReal (‖u y-x (A y)‖^2+‖n y-c • x (A y)‖^2) ∂P.map T)≤ENNReal.ofReal B →
    (∫⁻y,ENNReal.ofReal (‖x y‖^2) ∂(P.map T).map A)≤ENNReal.ofReal B →
    (∫z,‖w (T z)‖^2 ∂P)≤R → (∫z,‖v (A (T z))‖^2 ∂P)≤R →
    |(∫z,inner ℝ (u (T z)) (w (T z)) ∂P)/β-(∫z,inner ℝ (x (A (T z))) (v (A (T z))) ∂P)/β|≤2*B+5*R := by
  intro u n w x v low high rough₀ rough₁
  have i₀(L:X→L[ℝ]U):MemLp (mark (logRatio F g) L ∘ T) 2 P:=(l₀.symm ▸ d₀.2.2.2.1 L).comp_of_map mt.aemeasurable
  have mA:Measurable (A ∘ T):=A.continuous.measurable.comp mt
  have i₁(L:X→L[ℝ]V):MemLp (mark (logRatio F' q) L ∘ A ∘ T) 2 P:=(l₁.symm ▸ d₁.2.2.2.1 L).comp_of_map mA.aemeasurable
  have fixed:=V0903TimeFubiniPair.fixed P (u ∘ T) (x ∘ A ∘ T) (w ∘ T) (v ∘ A ∘ T)
    (i₀ _) (i₁ _) (i₀ _) (i₁ _) hb
  have measU:=continuous_mark (logRatio F g) d₀.2.2.1 Y
  have measX:=continuous_mark (logRatio F' q) d₁.2.2.1 Y'
  have mPos:Measurable (fun y=>ENNReal.ofReal (‖u y-x (A y)‖^2)):=
    ((measU.sub (measX.comp A.continuous)).norm.pow 2).measurable.ennreal_ofReal
  have pu:(∫z,‖u (T z)-x (A (T z))‖^2 ∂P)≤B:=by
    apply (ENNReal.ofReal_le_ofReal_iff b).1
    rw [ofReal_integral_eq_lintegral_ofReal
      (show Integrable (fun z=>‖u (T z)-x (A (T z))‖^2) P from ((i₀ Y).sub (i₁ Y')).integrable_norm_pow' (p:=2))
      (ae_of_all _ fun _=>sq_nonneg _),←lintegral_map mPos mt]
    exact (lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _)))).trans low
  have px:(∫z,‖x (A (T z))‖^2 ∂P)≤B:=by
    have mX:Measurable (fun y=>ENNReal.ofReal (‖x y‖^2)):=((measX.norm.pow 2).measurable.ennreal_ofReal)
    rw [Measure.map_map A.continuous.measurable mt,lintegral_map mX mA] at high
    apply (ENNReal.ofReal_le_ofReal_iff b).1
    rw [ofReal_integral_eq_lintegral_ofReal (show Integrable (fun z=>‖x (A (T z))‖^2) P from (i₁ Y').integrable_norm_pow' (p:=2))
      (ae_of_all _ fun _=>sq_nonneg _)]
    exact high
  have d(p q:X):‖p-q‖^2≤2*(‖p‖^2+‖q‖^2):=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith only [sq_nonneg (‖p‖-‖q‖)])
  have sw:(∫z,‖w (T z)-v (A (T z))‖^2 ∂P)≤4*R:=by
    have fi:Integrable (fun z=>‖w (T z)‖^2) P:=(i₀ O).integrable_norm_pow' (p:=2)
    have gi:Integrable (fun z=>‖v (A (T z))‖^2) P:=(i₁ O').integrable_norm_pow' (p:=2)
    have wi:Integrable (fun z=>‖w (T z)-v (A (T z))‖^2) P:=((i₀ O).sub (i₁ O')).integrable_norm_pow' (p:=2)
    have H:=integral_mono wi (show Integrable (fun z=>2*(‖w (T z)‖^2+‖v (A (T z))‖^2)) P from (fi.add gi).const_mul 2)
      (fun z=>d _ _)
    rw [integral_const_mul,integral_add fi gi] at H
    linarith only [H,rough₀,rough₁]
  exact fixed.trans (by dsimp only [Function.comp_apply];linarith only [pu,px,sw,rough₀])
end
end ColdStartV13.V0903TimeUniformPair
#assert_standard_axioms ColdStartV13.V0903TimeUniformPair.actual
