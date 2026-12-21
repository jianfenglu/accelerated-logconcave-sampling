import ColdStartV13.V0903TimeScoreCoordinates
import ColdStartV13.VisitTerminalNativeUpperScores
import ColdStartV13.VisitTerminalNativeWholeScoreVectorProjection
import ColdStartV13.OUProjection

namespace ColdStartV13.V0903TimeRoughMomentum
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning (Space)
open VisitComplementDensity (pairDensity stdDensity_contDiff stdDensity_pos)
open RelativeDeBruijn (densityLaw logRatio)
open V0903TimeScoreCoordinates (mark mark_apply)
open scoped MeasureTheory
noncomputable section
variable {A E:Type*} [NormedAddCommGroup A][NormedSpace ℝ A][FiniteDimensional ℝ A][MeasurableSpace A][BorelSpace A]
    [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
    {d:ℕ}
local notation "X" => Space d

/-- A domain-only estimate uniform over the compact precision bracket:
differentiate only the second, independent Gaussian. In particular no
assumption about the law of the old bank conditional on Y,N is made.
The quantitative remainder estimate uses the precision entropy price,
not this rough bound. -/
theorem actual (baseVol:Measure (A×X))[baseVol.IsAddHaarMeasure](ν:Measure E)[ν.IsAddHaarMeasure]
    (f:A→ℝ)(cf:Differentiable ℝ f)(pf:∀x,0<f x)[IsProbabilityMeasure (densityLaw baseVol (pairDensity (E:=X) f))]
    (p q:E→ℝ)(cp:ContDiff ℝ 2 p)(pp:∀x,0<p x)(cq:ContDiff ℝ 2 q)(pq:∀x,0<q x)
    (T:A×X→L[ℝ]E)(L:X→L[ℝ]E)(O:E→L[ℝ]X)(σ:ℝ)(row:∀v,T (0,σ⁻¹ • v)=L v)
    (ref:∀y v,fderiv ℝ (log ∘ q) y (L v)= -inner ℝ v (O y))
    (law:(densityLaw baseVol (pairDensity f)).map T=densityLaw ν p)
    (iW:MemLp (mark (logRatio p q) L) 2 (densityLaw ν p))(iO:MemLp O 2 (densityLaw ν p))
    (iM:MemLp (fun x:A×X=>O (T x)-σ⁻¹ • x.2) 2 (densityLaw baseVol (pairDensity f))) :
    let Z:=densityLaw baseVol (pairDensity (E:=X) f)
    let M:=fun x:A×X=>O (T x)-σ⁻¹ • x.2
    let K:=logRatio p q
    let e:=fun y=>mark K L y
    (fun x=>e (T x))=ᵐ[Z] Z[M|MeasurableSpace.comap T inferInstance] ∧
      (∫x,‖e (T x)‖^2 ∂Z)≤∫x,‖M x‖^2 ∂Z := by
  intro Z M K e
  let :IsProbabilityMeasure (densityLaw ν p):=law ▸ (Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).2 inferInstance
  have dD:Differentiable ℝ (pairDensity (E:=X) f):=(cf.comp differentiable_fst).mul
    ((stdDensity_contDiff.differentiable (by norm_num)).comp differentiable_snd)
  have pD(x:A×X):0<pairDensity f x:=mul_pos (pf x.1) (stdDensity_pos _)
  have cs:ContDiff ℝ 2 K:=(cp.log (fun x=>(pp x).ne')).sub (cq.log (fun x=>(pq x).ne'))
  have E:(fun x=>e (T x))=ᵐ[Z] (fun x=>(1:ℝ) • Z[M|MeasurableSpace.comap T inferInstance] x):=by
    apply VisitTerminalNativeBasisProjection.vectors Z T M (iM.integrable (by norm_num)) e 1
    intro j
    let v:=VisitActualMatrixAdjoint.std (I:=Fin d) j
    let b:=fun y=>inner ℝ v (O y)
    let z:=fun x:A×X=>inner ℝ (M x) v
    let w:=fun y=>inner ℝ (e y) v
    have iz:Integrable z Z:=((iM.continuousLinearMap_comp (innerSL ℝ v)).integrable (by norm_num)).congr
      (ae_of_all _ fun y=>(real_inner_comm v (M y)).symm)
    have iw:Integrable w (densityLaw ν p):=((iW.continuousLinearMap_comp (innerSL ℝ v)).integrable (by norm_num)).congr
      (ae_of_all _ fun y=>(real_inner_comm v (e y)).symm)
    have ib:Integrable b (densityLaw ν p):=(iO.continuousLinearMap_comp (innerSL ℝ v)).integrable (by norm_num)
    have E:=VisitTerminalUpperScoreRegression.true_score baseVol ν _ _ dD pD (cp.differentiable (by norm_num)) pp T law
      (0,σ⁻¹ • v) b (continuous_const.inner O.continuous).measurable z w
      ((V0903TimeScoreCoordinates.continuous_mark K cs L).inner continuous_const).measurable
      (fun x=>by
        dsimp only [z,b,M]
        rw [V0903TimeScoreCoordinates.gaussian f cf pf,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
          real_inner_comm (O (T x)),real_inner_comm x.2]
        ring)
      (fun y=>by
        change inner ℝ (mark K L y) v=_
        rw [mark_apply,row]
        have h:=(((cp.log (fun x=>(pp x).ne')).differentiable (by norm_num) y).hasFDerivAt.sub
          ((cq.log (fun x=>(pq x).ne')).differentiable (by norm_num) y).hasFDerivAt).fderiv
        change fderiv ℝ K y=_ at h
        rw [h,sub_apply]
        change fderiv ℝ (log ∘ p) y (L v)-fderiv ℝ (log ∘ q) y (L v)=_
        rw [ref,sub_neg_eq_add]) iz iw ib
    filter_upwards [E] with y hy
    rw [one_mul];exact hy.symm
  simp only [one_smul] at E
  refine ⟨E,?_⟩
  have e₀:=integral_congr_ae (E.mono fun _ h=>congrArg (fun x:X=>‖x‖^2) h)
  rw [e₀]
  have disc:=OUProjection.integral_sq_norm_sub_condExp T.continuous.measurable.comap_le iM
  have pos:0≤∫x,‖M x-Z[M|MeasurableSpace.comap T inferInstance] x‖^2 ∂Z:=integral_nonneg (fun x=>sq_nonneg _)
  linarith only [disc,pos]
end
end ColdStartV13.V0903TimeRoughMomentum
#assert_standard_axioms ColdStartV13.V0903TimeRoughMomentum.actual
