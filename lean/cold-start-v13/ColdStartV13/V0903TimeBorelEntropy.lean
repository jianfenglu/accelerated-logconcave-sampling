import ColdStartV13.V0903TimeBorelWindow
import ColdStartV13.RelativeDeBruijn
import ColdStartV13.Reuse.TauCeti.ConditionalKL
import Mathlib.Topology.Order.ProjIcc
namespace ColdStartV13.V0903TimeBorelEntropy
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open RelativeDeBruijn (densityLaw)
open scoped Topology
noncomputable section
variable {B Y:Type*} [MeasurableSpace B] [MeasurableSpace Y]
/-- A jointly Borel family of the normalized Haar windows gives a jointly
Borel (finite or infinite) KL against the actual fixed target. -/
theorem entropy [MeasurableSpace.CountableOrCountablyGenerated B Y] (n:Measure Y) [SFinite n]
    (p:B→Y→ℝ)(mp:Measurable p.uncurry)(h:∀t,IsProbabilityMeasure (densityLaw n (p t)))
    (R:Measure Y) [IsFiniteMeasure R] :
    Measurable fun t=>(klDiv (densityLaw n (p t)) R).toReal := by
  let K:Kernel B Y:=Kernel.withDensity (Kernel.const B n) (fun t y=>ENNReal.ofReal (p t y))
  have eqn(t):K t=densityLaw n (p t):=Kernel.withDensity_apply _ mp.ennreal_ofReal t
  let : IsMarkovKernel K:=⟨fun t=>(eqn t) ▸ h t⟩
  have e:=(Kernel.measurable_klDiv K (Kernel.const B R)).ennreal_toReal
  simpa only [eqn,Kernel.const_apply] using e

/-- It suffices to know the actual normalized law at the observed
interior times. A Borel retraction to the interior agrees locally with the
identity there; a price at an unachieved sampled endpoint is unnecessary. -/
theorem rate {a b:ℝ} (ab:a<b)
    (J:B→ℝ→ℝ)(mJ:Measurable (fun w:Ioo a b×B=>J w.2 w.1.val))
    (dJ:∀t∈Ioo a b,∀p,DifferentiableAt ℝ (J p) t) :
    Measurable (fun w:Ioo a b×B=>deriv (J w.2) w.1.val) := by
  let A:=Ioo a b×B
  obtain ⟨r,mr,retract⟩:=measurableSet_Ioo.exists_measurable_proj (Set.nonempty_Ioo.mpr ab)
  let F:=fun w:ℝ×A=>J w.2.2 (r w.1).val
  have mF:Measurable F:=mJ.comp ((mr.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  let T:=fun w:A=>w.1.val
  have mT:Measurable T:=measurable_subtype_coe.comp measurable_fst
  have same(w:A):(fun u=>F (u,w))=ᶠ[𝓝 (T w)] J w.2:=by
    filter_upwards [isOpen_Ioo.mem_nhds w.1.property] with u hu
    dsimp only [F]
    exact congrArg (J w.2) (congrArg Subtype.val (retract ⟨u,hu⟩))
  have diff(w:A):DifferentiableAt ℝ (fun u=>F (u,w)) (T w):=(dJ _ w.1.property w.2).congr_of_eventuallyEq (same w)
  have measurableRate:=V0903TimeBorelWindow.rate F mF T mT diff
  have equal (w:A):deriv (fun u=>F (u,w)) (T w)=deriv (J w.2) (T w):=(same w).deriv_eq
  rw [show (fun w:Ioo a b×B=>deriv (J w.2) w.1.val)=(fun w:A=>deriv (fun u=>F (u,w)) (T w)) from funext fun w=>(equal w).symm]
  exact measurableRate
end
end ColdStartV13.V0903TimeBorelEntropy
#assert_standard_axioms ColdStartV13.V0903TimeBorelEntropy.entropy
#assert_standard_axioms ColdStartV13.V0903TimeBorelEntropy.rate
