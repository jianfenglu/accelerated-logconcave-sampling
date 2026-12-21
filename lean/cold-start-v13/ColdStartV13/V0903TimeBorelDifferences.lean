import ColdStartV13.V0903TimeBorelPair
namespace ColdStartV13.V0903TimeBorelDifferences
open MeasureTheory ContinuousLinearMap
open RelativeDeBruijn (densityLaw logRatio)
open V0903TimeScoreCoordinates (mark)
open VisitArrayConditioning (Space)
noncomputable section
variable {A E Y:Type*}[MeasurableSpace A][NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
    [NormedAddCommGroup Y][NormedSpace ℝ Y][FiniteDimensional ℝ Y][MeasurableSpace Y][BorelSpace Y] {d:ℕ}
local notation "X" => Space d

/-- Square differences of the canonical physical Haar scores are
jointly Borel in all parameters, including precision. Both scores are
evaluated using one old receiver and its genuine deterministic shear.
This works for all three signed clock tests, with c=1 or c=1/2. -/
theorem actual (ν:Measure E)[SFinite ν](F:A→E→ℝ)(F':A→Y→ℝ)(mF:Measurable F.uncurry)(mF':Measurable F'.uncurry)
    (pF:∀a y,0<F a y)(g:E→ℝ)(g':Y→ℝ)(mg:Measurable g)(mg':Measurable g')
    (dF:∀a,Differentiable ℝ (logRatio (F a) g))(dF':∀a,Differentiable ℝ (logRatio (F' a) g'))
    (D:E→L[ℝ]Y)(U:X→L[ℝ]E)(V:X→L[ℝ]Y)(c:ℝ):
    Measurable fun a=>∫y,‖mark (logRatio (F a) g) U y-c • mark (logRatio (F' a) g') V (D y)‖^2 ∂densityLaw ν (F a) := by
  let u:=fun z:A×E=>mark (logRatio (F z.1) g) U z.2
  let v:=fun z:A×Y=>mark (logRatio (F' z.1) g') V z.2
  let f:=fun z:A×E=>‖u z-c • v (z.1,D z.2)‖^2
  have mu:Measurable u:=V0903TimeBorelPair.coordinate (fun t=>logRatio (F t) g) (mF.log.sub ((mg.comp measurable_snd).log)) dF U
  have mv:Measurable v:=V0903TimeBorelPair.coordinate (fun t=>logRatio (F' t) g') (mF'.log.sub ((mg'.comp measurable_snd).log)) dF' V
  have mf:Measurable f:=(mu.sub ((mv.comp (measurable_fst.prodMk (D.continuous.measurable.comp measurable_snd))).const_smul c)).norm.pow_const 2
  let H:=fun a=>∫y,F a y*f (a,y) ∂ν
  have mH:Measurable H:=(mF.mul mf).stronglyMeasurable.integral_prod_right'.measurable
  convert! mH using 1
  funext a
  unfold densityLaw
  have ma:Measurable (F a):=mF.comp (measurable_const.prodMk measurable_id)
  rw [integral_withDensity_eq_integral_toReal_smul ma.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y=>by simp only [ENNReal.toReal_ofReal (pF a y).le,smul_eq_mul];rfl)
end
end ColdStartV13.V0903TimeBorelDifferences
#assert_standard_axioms ColdStartV13.V0903TimeBorelDifferences.actual
