import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitMomentumRegression
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Joint Borel conditional Gaussian density on the genuine retained kernel
input, with no choice of a precision-indexed conditional version. -/
namespace ColdStartV13.V0808MixedT4PhysicalBorel
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMomentumRegression (absoluteGain physicalNoiseVariance scaledPrior)
open ColdStartV13.HeatEquation (density prefactor weight)
noncomputable section
variable {R : Type*} [MeasurableSpace R] {d : ℕ}
local notation "X" => Space d

theorem conditional_density (K : Kernel R X) [IsMarkovKernel K] (c : ℝ) :
    Measurable (fun q : R×(ℝ×X)=>
      density (scaledPrior (K q.1) c q.2.1) (physicalNoiseVariance c q.2.1) q.2.2) := by
  let J : Kernel (R×(ℝ×X)) X := K.comap Prod.fst measurable_fst
  let b := absoluteGain c
  let s := physicalNoiseVariance c
  have hb : Measurable b := by
    unfold b absoluteGain VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have hs : Measurable s := measurable_const.sub (hb.pow_const 2)
  have hW : Measurable (fun q : (R×(ℝ×X))×X=>weight (s q.1.2.1) q.1.2.2 (b q.1.2.1 • q.2)) := by
    unfold weight
    fun_prop
  have hI := (hW.stronglyMeasurable.integral_kernel_prod_right' (κ:=J)).measurable
  have hP : Measurable (fun q : R×(ℝ×X)=>prefactor X (s q.2.1)) := by
    unfold prefactor
    fun_prop
  have hEq (q : R×(ℝ×X)) :
      prefactor X (s q.2.1)*(∫ x,weight (s q.2.1) q.2.2 (b q.2.1 • x) ∂K q.1) =
        density (scaledPrior (K q.1) c q.2.1) (physicalNoiseVariance c q.2.1) q.2.2 := by
    let p := q.2.1
    let o := q.2.2
    have hm : Measurable (fun y : X=>b p • y) := by fun_prop
    have hO : Measurable (weight (s p) o : X→ℝ) := by unfold weight; fun_prop
    change prefactor X (s p)*(∫ x,weight (s p) o (b p • x) ∂K q.1)=
      prefactor X (s p) * (∫ y,weight (s p) o y ∂(K q.1).map (fun x : X=>b p • x))
    rw [integral_map hm.aemeasurable hO.aestronglyMeasurable]
  rw [←funext hEq]
  exact hP.mul hI

end
end ColdStartV13.V0808MixedT4PhysicalBorel
#assert_standard_axioms ColdStartV13.V0808MixedT4PhysicalBorel.conditional_density
