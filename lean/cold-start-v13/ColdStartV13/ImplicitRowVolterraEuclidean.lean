import ColdStartV13.ImplicitRowPathExact
import ColdStartV13.ImplicitRowUniformIntegral

/-!
# Exact continuum normalized Appendix A bound for the actual Volterra equation
-/

namespace ColdStartV13.ImplicitRowVolterraEuclidean

open Filter Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowFinitePrimitive
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowPathExact
open ColdStartV13.ImplicitRowUniformIntegral
open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 750000 in
/-- Genuine source coefficient estimate for actual normalized
analytic Volterra paths with affine input and H=aI. The premise
hForce uses only the primitive force jets (verified separately
for the Gaussian posterior), not the implicit path jets. -/
theorem actual_volterra_euclidean_rows (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (f : ℝ→V ι→V ι) (Y d Q : V ι→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (hQ : ContDiff ℝ ω Q)
    (hf : ∀ t,ContDiff ℝ ω (f t))
    (hEq : ∀ y,Y y-d y=prefixCLM A hA (Q y))
    (hFQ : ∀ y t,extendFamily Q y t=f t (extendFamily Y y t))
    (D : ℝ→V ι→L[ℝ]V ι) (z : ℝ→V ι) (hD : ∀ t,‖D t‖≤1)
    (hAff : ∀ y t,extendFamily d y t=D t y+z t)
    (x : V ι) {a L : ℝ} (ha : 0≤a) (hL : 0≤L) (hα : a*L≤1/8)
    (hMass : (∫ t in Icc (0:ℝ) 1,|A t|)≤L)
    (hFjet : ∀ k,Continuous (fun t=>jet (f t) (extendFamily Y x t) k))
    (hForce : ∀ j k,0<k →
        allSplits (coeffTensor (jet (f j) (extendFamily Y x j) k)) (a*(2:ℝ)^k) ∧
        allTests (coeffTensor (jet (f j) (extendFamily Y x j) k)) (fun _ w=>Real.sqrt (energy w)) (a*(2:ℝ)^k))
    {k : ℕ} (hk : 0<k) :
    (a*L)*(8:ℝ)^k ∈ budgetSet (rowTensor (extendFamily Y) (extendFamily d) x k)
      (fun _ w=>Real.sqrt (energy w)) := by
  have hD' : extendFamily d = fun y t=>D t y+z t := funext (fun y=>funext (hAff y))
  rw [hD']
  apply actual_integral_euclidean_rows (μ:=volume) (prefixWeight A) f (extendFamily Y)
    (extendFamily_contDiff Y hY) D z hD x ha hL hα
    (prefixWeight_integrable A hA) (fun i=>(prefixWeight_mass A hA i).trans hMass)
    hForce _ _ _ hk
  · intro n
    rw [← hD']
    exact pathRow_uniform_hs Y d hY hd x n
  · intro i n γ w
    exact prefixWeight_mul_integrable A hA _
      (orderedTensor_extend_continuous f Y hY x hFjet γ w) i
  · intro i n
    rw [← hD']
    exact actual_path_ordered_row A hA f Y d Q hY hQ hf hFQ hEq x hFjet n i

end
end ColdStartV13.ImplicitRowVolterraEuclidean
