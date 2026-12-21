import ColdStartV13.ImplicitRowKernelExact

/-!
# Exact normalized continuum row bound for represented signed kernels
-/

namespace ColdStartV13.ImplicitRowKernelEuclidean

open Filter Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowFinitePrimitive
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowPathExact
open ColdStartV13.ImplicitRowUniformIntegral ColdStartV13.ImplicitRowKernelExact
open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 850000 in
/-- The arbitrary endpoint-dependent kernel affects the true
continuum row budget only through its absolute row mass.
Applicable to finite sums of signed gain-prefix operators with
jointly varying endpoint coefficients. -/
theorem actual_kernel_euclidean_rows (K : ℝ→ℝ→ℝ) (hK : ∀ i,Integrable (K i) pathMeasure)
    (B : C(UnitInterval,V ι)→L[ℝ]C(UnitInterval,V ι))
    (hB : ∀ v i,B v (projIcc (0:ℝ) 1 zero_le_one i)=∫ t,K i t • extend v t ∂pathMeasure)
    (f : ℝ→V ι→V ι) (Y d Q : V ι→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (hQ : ContDiff ℝ ω Q)
    (hf : ∀ t,ContDiff ℝ ω (f t))
    (hEq : ∀ y,Y y-d y=B (Q y))
    (hFQ : ∀ y t,extendFamily Q y t=f t (extendFamily Y y t))
    (D : ℝ→V ι→L[ℝ]V ι) (z : ℝ→V ι) (hD : ∀ t,‖D t‖≤1)
    (hAff : ∀ y t,extendFamily d y t=D t y+z t)
    (x : V ι) {a L : ℝ} (ha : 0≤a) (hL : 0≤L) (hα : a*L≤1/8)
    (hMass : ∀ i,(∫ t,|K i t| ∂pathMeasure)≤L)
    (hFjet : ∀ k,Continuous (fun t=>jet (f t) (extendFamily Y x t) k))
    (hForce : ∀ j k,0<k →
      allSplits (coeffTensor (jet (f j) (extendFamily Y x j) k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (jet (f j) (extendFamily Y x j) k)) (fun _ w=>Real.sqrt (energy w)) (a*(2:ℝ)^k))
    {k : ℕ} (hk : 0<k) :
    (a*L)*(8:ℝ)^k ∈ budgetSet (rowTensor (extendFamily Y) (extendFamily d) x k)
      (fun _ w=>Real.sqrt (energy w)) := by
  have hD' : extendFamily d = fun y t=>D t y+z t := funext (fun y=>funext (hAff y))
  rw [hD']
  apply actual_integral_euclidean_rows (μ:=pathMeasure) K f (extendFamily Y)
    (extendFamily_contDiff Y hY) D z hD x ha hL hα
    (fun i=>(hK i).abs) hMass hForce _ _ _ hk
  · intro n
    rw [← hD']
    exact pathRow_uniform_hs Y d hY hd x n
  · intro i n γ w
    exact pathMeasure_mul_integrable _ _ (hK i)
      (orderedTensor_extend_continuous f Y hY x hFjet γ w)
  · intro i n
    rw [← hD']
    exact actual_kernel_ordered_row K hK B hB f Y d Q hY hQ hf hFQ hEq x hFjet n i

end
end ColdStartV13.ImplicitRowKernelEuclidean
