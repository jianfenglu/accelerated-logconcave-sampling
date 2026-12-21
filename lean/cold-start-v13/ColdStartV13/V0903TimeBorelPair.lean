import ColdStartV13.V0903TimeScoreCoordinates
import ColdStartV13.VisitTerminalBorelJets
import Mathlib.MeasureTheory.Integral.Prod
namespace ColdStartV13.V0903TimeBorelPair
open MeasureTheory InnerProductSpace ContinuousLinearMap
open VisitArrayConditioning (Space)
open V0903TimeScoreCoordinates (mark mark_apply)
open RelativeDeBruijn (densityLaw logRatio)
noncomputable section
variable {B E:Type*}[MeasurableSpace B][NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
    {d:ℕ}
local notation "X" => Space d

/-- Borel in clock and precision together: take directional difference
quotients in X around the retained point rather than choosing a
parameter-dependent conditional momentum field. -/
theorem derivative (K:B→E→ℝ)(mk:Measurable K.uncurry)(dk:∀b,Differentiable ℝ (K b))(L:X→L[ℝ]E)(v:X):
    Measurable (fun w:B×E=>fderiv ℝ (K w.1) w.2 (L v)) := by
  let F:=fun w:B×E=> fun u:X=>K w.1 (w.2+L u)
  have mF:Measurable F.uncurry:=mk.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).add (L.continuous.measurable.comp measurable_snd)))
  have dF(w:B×E):Differentiable ℝ (F w):=(dk w.1).comp (L.differentiable.const_add w.2)
  have J:=(VisitTerminalBorelJets.jet F mF dF v).comp (measurable_id.prodMk (measurable_const (a:=(0:X))))
  have equal (w:B×E):fderiv ℝ (F w) 0 v=fderiv ℝ (K w.1) w.2 (L v):=by
    have G:HasFDerivAt (fun u=>w.2+L u) L (0:X):=L.hasFDerivAt.const_add w.2
    have h:=(dk w.1 (w.2+L 0)).hasFDerivAt.comp (0:X) G
    exact congrArg (fun R:X→L[ℝ]ℝ=>R v) (by simpa only [map_zero,add_zero] using h.fderiv)
  change Measurable (fun w:B×E=>fderiv ℝ (F w) (0:X) v) at J
  rw [←funext equal]
  exact J

theorem coordinate (K:B→E→ℝ)(mk:Measurable K.uncurry)(dk:∀b,Differentiable ℝ (K b))(L:X→L[ℝ]E):
    Measurable (fun w:B×E=>mark (K w.1) L w.2) := by
  let b:=stdOrthonormalBasis ℝ X
  have rep (w:B×E):mark (K w.1) L w.2=
      ∑i,fderiv ℝ (K w.1) w.2 (L (b i)) • b i:=by
    rw [←b.sum_repr' (mark (K w.1) L w.2)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm,mark_apply]
  simp_rw [rep]
  exact Finset.measurable_sum _ (fun _ _=>(derivative K mk dk L _).smul measurable_const)

theorem actual (n:Measure E)[SFinite n](p:B→E→ℝ)(mp:Measurable p.uncurry)(pp:∀t y,0<p t y)
    (q:E→ℝ)(mq:Measurable q)(dp:∀b,Differentiable ℝ (logRatio (p b) q))(L R:X→L[ℝ]E):
    Measurable (fun t=>∫y,inner ℝ (mark (logRatio (p t) q) L y) (mark (logRatio (p t) q) R y) ∂densityLaw n (p t)) := by
  let K:=fun t=>logRatio (p t) q
  have mK:Measurable K.uncurry:=mp.log.sub ((mq.comp measurable_snd).log)
  have Borel:=mp.mul (continuous_inner.measurable.comp ((coordinate K mK dp L).prodMk (coordinate K mK dp R)))
  have meas:=Borel.stronglyMeasurable.integral_prod_right' (ν:=n)
  convert! meas.measurable using 1
  funext t
  symm
  unfold densityLaw
  have mpt:Measurable (p t):=mp.comp (measurable_const.prodMk measurable_id)
  rw [integral_withDensity_eq_integral_toReal_smul mpt.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by simp only [ENNReal.toReal_ofReal (pp t y).le,smul_eq_mul];rfl)
end
end ColdStartV13.V0903TimeBorelPair
#assert_standard_axioms ColdStartV13.V0903TimeBorelPair.actual
