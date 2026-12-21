import ColdStartV13.RegSpacePathForces
import ColdStartV13.ImplicitRowGainNorm

/-!
# True analytic posterior center path for endpoint-dependent gains
-/

namespace ColdStartV13.RegSpaceGainAnalytic

open Set MeasureTheory
open ColdStartV13.GaussianSobolev
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpacePathForces
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowGainKernel ColdStartV13.ImplicitRowGainNorm
open scoped ContDiff

noncomputable section

variable {ι J X : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 950000 in
/-- Actual analytic center equation for finitely many gain
components. Taking g_j(t)=-r²·gain_j(t) and A_j as the gain
tangent gives the endpoint-weighted form in Appendix A.
No discretization is part of the construction. -/
theorem posterior_gain_center_solution (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    (r : C(UnitInterval,ℝ)) (hr : ∀ t,0<r t) {R : NNReal} (hR : 0<R)
    (hRr : ∀ t,2*(R:ℝ)≤r t)
    (g : J→C(UnitInterval,ℝ)) (A : J→ℝ→ℝ) (hA : ∀ j,IntegrableOn (A j) (Icc 0 1) volume)
    {L : NNReal} (hMass : (∑ j,‖g j‖ * ∫ t in Icc (0:ℝ) 1,|A j t|)≤(L:ℝ))
    (hsmall : (a:ℝ)*(L:ℝ)≤1/8)
    (d : X→C(UnitInterval,V ι)) (hd : ContDiff ℝ ω d) :
    ∃ Y : X→C(UnitInterval,V ι), ContDiff ℝ ω Y ∧
      (∀ x i,Y x (projIcc (0:ℝ) 1 zero_le_one i) =
        d x (projIcc (0:ℝ) 1 zero_le_one i) + ∫ s,gainKernel g A i s •
          posteriorForce F (extend r s) (extend (Y x) s) ∂pathMeasure) := by
  let B := gainOperator (E:=V ι) g A hA
  have hB : ‖B‖₊≤L := by exact_mod_cast (gainOperator_norm_le (E:=V ι) g A hA).trans hMass
  have hb : L*(2*a)<1 := by
    have h : (L:ℝ)*(2*(a:ℝ))<1 := by nlinarith
    exact_mod_cast h
  obtain ⟨Y,hY,hEq⟩ := actual_path_solution F ha hF hcv hL hZ r hr hR hRr B hB hb d hd
  refine ⟨Y,hY,fun x i=>?_⟩
  let t := projIcc (0:ℝ) 1 zero_le_one i
  have hE := congrArg (fun v : C(UnitInterval,V ι)=>v t) (hEq x)
  change Y x t=d x t+B (pathForce F hZ r hr (Y x)) t at hE
  rw [hE,gainOperator_kernel g A hA]
  rfl

end
end ColdStartV13.RegSpaceGainAnalytic
