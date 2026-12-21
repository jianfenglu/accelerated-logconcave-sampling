import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0903TimeWindow
import ColdStartV13.VisitTerminalBorelJets
import Mathlib.MeasureTheory.Integral.Prod

namespace ColdStartV13.V0903TimeBorelWindow
open MeasureTheory ProbabilityTheory Real Filter Set
open VisitArrayConditioning (Space)
open V0903TimeWindow (window)
open private timeStep_to_zero from ColdStartV13.OUIntegratedMark
open scoped Topology
noncomputable section
variable {B S : Type*} [MeasurableSpace B] [MeasurableSpace S] {d:ℕ}
local notation "X" => Space d
local notation "Tape" => (S×X)×X

/-- The old rate on the closed time window gives joint measurability of
the old law without differentiating its full multivariable chart. -/
theorem source (I:Set ℝ) (f:ℝ→S→ℝ) (h:∀t∈I,Measurable (f t))
    (j:∀t∈I,∀z,DifferentiableAt ℝ (fun u=>f u z) t) :
    Measurable (fun w:I×S=>f w.1.val w.2) := by
  apply measurable_uncurry_of_continuous_of_measurable (u:=fun t:I=>f t.val)
  · intro z
    exact continuousOn_iff_continuous_domRestrict.mp (fun t ht=>(j t ht z).continuousAt.continuousWithinAt)
  · exact fun t=>h t t.property

theorem window_borel (u:B→ℝ)(x y:B→X)(mu:Measurable u)(mx:Measurable x)(my:Measurable y) :
    Measurable fun t=>window (u t) (x t) (y t) := by
  unfold window
  fun_prop

/-- Joint normalized density of either true physical window, retaining
both innovation reads and integrating the actual discarded Haar fibre. -/
theorem normalized {Y Z:Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (q:Measure Z) [SFinite q] (dropMap:Y×Z→Tape) (hd:Measurable dropMap)
    (f:B→S→ℝ) (mf:Measurable f.uncurry) (A C:B→S→X) (mA:Measurable A.uncurry) (mC:Measurable C.uncurry)
    (u v:B→ℝ)(mu:Measurable u)(mv:Measurable v) :
    Measurable fun w:B×Y=>∫z,let t:=dropMap (w.2,z)
      (f w.1 t.1.1*window (u w.1) (A w.1 t.1.1) t.1.2)*window (v w.1) (C w.1 t.1.1) t.2 ∂q := by
  let D:=fun w:(B×Y)×Z=>dropMap (w.1.2,w.2)
  have mD:Measurable D:=hd.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let K:=fun w:(B×Y)×Z=>(w.1.1,(D w).1.1)
  have mK:Measurable K:=(measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp (measurable_fst.comp mD))
  have m₀:=window_borel _ _ _ (mu.comp (measurable_fst.comp measurable_fst)) (mA.comp mK)
    (measurable_snd.comp (measurable_fst.comp mD))
  have m₁:=window_borel _ _ _ (mv.comp (measurable_fst.comp measurable_fst)) (mC.comp mK) (measurable_snd.comp mD)
  exact (((mf.comp mK).mul m₀).mul m₁).stronglyMeasurable.integral_prod_right'.measurable

/-- Difference quotients of the actual measurable KL family make its
physical derivative Borel jointly with arbitrary precision on the chosen
interior. No time continuity of the velocity, nor joint conditional
version of any of the three error rows, is needed. -/
theorem rate (K:ℝ×B→ℝ)(mK:Measurable K)(t:B→ℝ)(mt:Measurable t)
    (hd:∀b,DifferentiableAt ℝ (fun s=>K (s,b)) (t b)) :
    Measurable fun b=>deriv (fun s=>K (s,b)) (t b) := by
  let h:=fun n:ℕ=>((n:ℝ)+1)⁻¹
  let G:=fun n (b:B)=>(h n)⁻¹ • (K (t b+h n,b)-K (t b,b))
  have mG(n:ℕ):Measurable (G n):=(measurable_const (a:=(h n)⁻¹)).smul
    ((mK.comp ((mt.add (measurable_const (a:=h n))).prodMk measurable_id)).sub (mK.comp (mt.prodMk measurable_id)))
  apply measurable_of_tendsto_metrizable mG
  apply tendsto_pi_nhds.mpr
  intro b
  exact (hd b).hasDerivAt.tendsto_slope_zero.comp timeStep_to_zero
end
end ColdStartV13.V0903TimeBorelWindow
#assert_standard_axioms ColdStartV13.V0903TimeBorelWindow.normalized
#assert_standard_axioms ColdStartV13.V0903TimeBorelWindow.rate
