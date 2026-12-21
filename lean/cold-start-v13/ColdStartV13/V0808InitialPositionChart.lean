import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.VisitStackActualRootPrice
import ColdStartV13.VisitMovingInitialInverseJet
import ColdStartV13.VisitFreshInitialPricing
import ColdStartV13.VisitFreshSlopeBudget
import ColdStartV13.VisitInitialOutputMarkedEnergy

/-! Same original frozen-time fitted root: forward and inverse C³,
exact physical B_t and native primitive formula, and positive true
fibre determinant. The uniqueness field pins any later fitted
witness rather than selecting a competing chart. -/
namespace ColdStartV13.V0808InitialPositionChart
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped BigOperators
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitRootMomentumInverse (actual_initial_momentum_diffeomorphism_three_price primitiveWeight initialMomentumAt)
open ColdStartV13.VisitFreshInitialPricing (actual_root_price)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.ClockScheduledPathRenderer (initialWeight initialB)
open ColdStartV13.VisitGrid (Clock)
open ColdStartV13.VisitController (gridN order_gridN)
open ColdStartV13.ComparisonTableTree (rootRadius)
open ColdStartV13.ComparisonTableBounds (scheduled_row_inputs)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ∃ D : X→X≃X,
      (∀x z,D x z=initialMomentumAt C.frame C.p1 ((2*t,x),z)) ∧
      (∀x z,D x z=B C.frame t x z) ∧
      (∀x z,D x z=z-∑ j,primitiveWeight C.p C.p1 (2*t) j •
        C.frame.force (rootRadius C.p j) (C.frame.rootSolve x z j)) ∧
      ContDiff ℝ 3 (fun q : X×X=>D q.1 q.2) ∧
      ContDiff ℝ 3 (fun q : X×X=>(D q.1).symm q.2) ∧
      ∀x z,0<(fderiv ℝ (D x) z).det := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  obtain ⟨D,hD,_,hS,hI,_,_⟩ := actual_initial_momentum_diffeomorphism_three_price
    (depth:=0) hA C.k16 (show C.k=2^C.s from rfl) C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  obtain ⟨D',hD',hP⟩ := actual_root_price hA C.k16 (show C.k=2^C.s from rfl)
    C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have hSame : D=D' := funext (fun x=>Equiv.ext (fun z=>(hD x z).trans (hD' x z).symm))
  have hLit (x z : X) : D x z=z-∑ j,primitiveWeight C.p C.p1 (2*t) j •
      C.frame.force (rootRadius C.p j) (C.frame.rootSolve x z j) := hD x z
  have hChart (x z : X) : D x z=initialMomentumAt C.frame C.p1 ((2*t,x),z) := hLit x z
  have hB (x z : X) : D x z=B C.frame t x z := by
    have hw (j : Clock C.p) : initialWeight C.p (2*t) j=-primitiveWeight C.p C.p1 (2*t) j := by
      have h : j.val < Quadrature.order (gridN C.p)+1 := by
        rw [order_gridN C.p C.p1]
        exact j.isLt
      simp only [initialWeight,dite_eq_left h,primitiveWeight,neg_mul]
    rw [hLit]
    change _=z+∑ j,initialWeight C.p (2*t) j • C.frame.force (rootRadius C.p j) (C.frame.rootSolve x z j)
    simp only [hw,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
  refine ⟨D,hChart,hB,hLit,hS,hI,?_⟩
  rw [hSame]
  have ha1 : Precision.a C.A C.k≤1 := by
    have h := scheduled_row_inputs hA C.k16 (show C.k=2^C.s from rfl) C.cut
    exact pow_le_one₀ h.2.1.le (h.2.2.1.trans (by norm_num))
  have hS' : Differentiable ℝ (fun q : X×X=>D' q.1 q.2) := by
    rw [←hSame]
    exact hS.differentiable (by norm_num)
  intro x z
  have hb := VisitFreshSlopeBudget.actual_slope_budget
    (fun q : X×X=>D' q.1 q.2) hS'
    (fun x z x' z'=>((hP x z x' z').1).trans (mul_le_mul_of_nonneg_right ha1 (by positivity))) x z
  exact (VisitFreshSlopeBudget.det_and_inverse hb.1).1

end
end ColdStartV13.V0808InitialPositionChart

#assert_standard_axioms ColdStartV13.V0808InitialPositionChart.actual
#print axioms ColdStartV13.V0808InitialPositionChart.actual
