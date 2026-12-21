import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitRootMomentumInverse
import ColdStartV13.InitialBlockCoordinates

/-! Exact endpoint Fejér identity and actual fitted B_c. Extracted unchanged from 0624dece VisitImpulseConcreteClockCore. -/
namespace ColdStartV13.V0808GainPhysicalEndpointRead
open Finset MeasureTheory
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.InitialBlockCoordinates
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit
noncomputable section

/-- On the actual input terminal row, the primitive rule is exactly
the Fejér weight, not merely an approximation of it. -/
theorem primitive_one (p : ℕ) (hp : 1≤p) (j : Clock p) :
    primitiveWeight p hp 1 j=(1/2:ℝ)*fejer (gridN p) j := by
  classical
  let i : Grid (gridN p) := ⟨j.val, by rw [order_gridN p hp];exact j.isLt⟩
  have hM : 2≤(2:ℕ)^p := by simpa only [pow_one] using Nat.pow_le_pow_right (by norm_num : 0<(2:ℕ)) hp
  change (1/2:ℝ)*(∫ x in (0:ℝ)..1,(weightedFit (gridN p) (2^p) (Pi.single (M:=fun _ : Grid (gridN p) => ℝ) i 1)).eval x)=_
  rw [weightedFit_integral_mean (Pi.single (M:=fun _ : Grid (gridN p) => ℝ) i 1) hM (order_gridN p hp)]
  congr 1
  calc
    _ = fejer (gridN p) i * Pi.single (M:=fun _ : Grid (gridN p) => ℝ) i 1 i := by
      apply Finset.sum_eq_single i
      · intro k _ hki
        simp [hki]
      · simp
    _ = _ := by simp [i]

/-- The root coordinate of the actual terminal Ξ chart is the
B_c used in its conditional Gaussian RN defect. -/
theorem actual_Bc {p : ℕ} {q L : ℝ} {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (F : Frame p q L X)
    (hp : 1≤p) (x z : X) :
    z-∑ j,primitiveWeight p hp 1 j • F.force (rootRadius p j) (F.rootSolve x z j)
       =initialBlock F (x,z) := by
  simp only [primitive_one,initialBlock,rootCorrection,Finset.smul_sum,smul_smul]

end
end ColdStartV13.V0808GainPhysicalEndpointRead

#print axioms ColdStartV13.V0808GainPhysicalEndpointRead.primitive_one
#assert_standard_axioms ColdStartV13.V0808GainPhysicalEndpointRead.primitive_one
#print axioms ColdStartV13.V0808GainPhysicalEndpointRead.actual_Bc
#assert_standard_axioms ColdStartV13.V0808GainPhysicalEndpointRead.actual_Bc
