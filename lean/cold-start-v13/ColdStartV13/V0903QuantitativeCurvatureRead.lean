import ColdStartV13.VisitTerminalThreeMarkBudget
import ColdStartV13.StandardAxiomAudit

/-! Retain the Hessian at the *same observed position*. An exact
upper conditional momentum converts the upper-HZ projection into its
observed full-array integral, without an operator-norm substitution. -/
namespace ColdStartV13.V0903QuantitativeCurvatureRead
open MeasureTheory
open VisitTerminalProjectedLaw (cost)
open scoped ENNReal MeasureTheory
noncomputable section
variable {A B Y X:Type*}[mA:MeasurableSpace A][MeasurableSpace B][MeasurableSpace Y]
  [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
theorem actual (P:Measure A)[IsFiniteMeasure P](T:A→B)(mT:Measurable T)(y:B→Y)(my:Measurable y)
    (H:Y→(X→L[ℝ]X))(mH:StronglyMeasurable H){C:ℝ}(cap:∀v,‖H v‖≤C)
    (F:A→X)(mF:Measurable F)(iF:MemLp F 2 P)
    (z:B→X)(mz:Measurable z)
    (eq:P[F|MeasurableSpace.comap T inferInstance]=ᵐ[P] z ∘ T):
    ENNReal.ofReal (cost P T (fun v=>H (y (T v)) (F v)))=
      ∫⁻v,ENNReal.ofReal (‖H (y v) (z v)‖^2) ∂P.map T:=by
  let R:=MeasurableSpace.comap T inferInstance
  let :MeasurableSpace A:=mA
  let W:=fun v:B=>H (y v) (z v)
  let old:=fun v:A=>H (y (T v)) (F v)
  have mS:StronglyMeasurable (H ∘ y):=mH.comp_measurable my
  have ev:Continuous (fun s:(X→L[ℝ]X)×X=>s.1 s.2):=by fun_prop
  have mw:Measurable W:=ev.measurable.comp (mS.measurable.prodMk mz)
  have iw:=VisitTerminalThreeMarkBudget.weighted_mem P (y ∘ T) (my.comp mT) H mH C cap F mF iF
  have pu:=VisitTerminalWeightedRows.pull P T F (H ∘ y) mS (iF.integrable (by norm_num))
    (iw.integrable (by norm_num))
  have lp:=OUProjection.memLp_condExp mT.comap_le iF
  have wp:MemLp (W ∘ T) 2 P:=by
    have ms:Measurable (P[F|R]):=(stronglyMeasurable_condExp.mono mT.comap_le).measurable
    apply (VisitTerminalThreeMarkBudget.weighted_mem P (y ∘ T) (my.comp mT) H mH C cap _ ms lp).ae_eq
    exact eq.mono (fun t ht=>congrArg (H (y (T t))) ht)
  have e:cost P T old=∫t,‖W (T t)‖^2 ∂P:=pu.trans <| integral_congr_ae
    (eq.mono (fun t ht=>congrArg (fun v=>‖H (y (T t)) v‖^2) ht))
  change ENNReal.ofReal (cost P T old)=_
  have ii:Integrable (fun t=>‖W (T t)‖^2) P:=wp.integrable_norm_pow' (p:=2)
  change ENNReal.ofReal (cost P T old)=∫⁻v,ENNReal.ofReal (‖W v‖^2) ∂P.map T
  rw [e,ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ fun _=>sq_nonneg _),
    lintegral_map (mw.norm.pow_const 2).ennreal_ofReal mT]
end
end ColdStartV13.V0903QuantitativeCurvatureRead
#assert_standard_axioms ColdStartV13.V0903QuantitativeCurvatureRead.actual
