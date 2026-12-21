import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatEquation
import ColdStartV13.OUGradientBudget
import Mathlib.Probability.Kernel.Composition.WithDensity

set_option maxHeartbeats 350000

/-! Literal jointly parametrized physical OU Haar channel, and the original
high-spare/low-spare joint at a fixed retained array. The position x
does not move and the fresh OU noise appears exactly once. -/
namespace ColdStartV13.V0808MixedHeldNativeOUTransition
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.HeatEquation (weight prefactor normalizer density gaussian_observation_density)
open ColdStartV13.OUGradientBudget (observedPair observedPair_eq_ou)
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
local notation "V" => (volume : Measure X)
local notation "G" => stdGaussian X
local notation "S" => X×X

def alpha (s : ℝ) : ℝ := Real.exp (-s)
def variance (s : ℝ) : ℝ := 1-Real.exp (-2*s)
def trans (s : ℝ) (o y : X) : ℝ≥0∞ :=
  ENNReal.ofReal (prefactor X (variance s) * weight (variance s) y (alpha s • o))

theorem trans_measurable :
    Measurable (fun q : ℝ×S=>trans q.1 q.2.1 q.2.2) := by
  unfold trans prefactor weight variance alpha
  fun_prop

theorem trans_measurable_at (s : ℝ) : Measurable (fun q : S=>trans s q.1 q.2) := by
  unfold trans prefactor weight variance alpha
  fun_prop

theorem OU_measurable (s : ℝ) : Measurable (observedPair (E:=X) s) := by
  unfold observedPair
  fun_prop

theorem positive_variance {s : ℝ} (hs : 0<s) : 0<variance s := by
  unfold variance
  rw [sub_pos,←Real.exp_zero,Real.exp_lt_exp]
  linarith only [hs]

theorem transition_law {s : ℝ} (hs : 0<s) (o : X) :
    (G).map (fun g=>observedPair s (o,g))=(V).withDensity (trans s o) := by
  let u := variance s
  let y := alpha s • o
  have hU : 0<u := positive_variance hs
  have h := gaussian_observation_density (Measure.dirac y) hU
  have hF : Measurable (fun z : S=>z.1+Real.sqrt u • z.2) := by fun_prop
  rw [Measure.dirac_prod,Measure.map_map hF measurable_prodMk_left] at h
  have hr : (fun g=>observedPair s (o,g))=fun g=>y+Real.sqrt u • g :=
    funext fun g=>observedPair_eq_ou hs.le (o,g)
  rw [hr]
  refine h.trans ?_
  apply congrArg (V).withDensity
  funext a
  simp only [trans,density,normalizer,integral_dirac,y,u]

end
end ColdStartV13.V0808MixedHeldNativeOUTransition
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOUTransition.trans_measurable
#print axioms ColdStartV13.V0808MixedHeldNativeOUTransition.trans_measurable
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOUTransition.transition_law
#print axioms ColdStartV13.V0808MixedHeldNativeOUTransition.transition_law
