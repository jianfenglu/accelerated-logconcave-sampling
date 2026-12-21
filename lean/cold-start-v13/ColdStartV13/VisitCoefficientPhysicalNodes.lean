import ColdStartV13.VisitCoefficientPhysicalCube
import ColdStartV13.VisitCoefficientCubeRegularity
import ColdStartV13.VisitCoefficientSpareEndpointError
import ColdStartV13.VisitGaussianCubeAndFejer
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitGaussianZeroMismatch
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
namespace ColdStartV13.VisitCoefficientPhysicalNodes
open Set ColdStartV13.Quadrature MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitController
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularSource ColdStartV13.VisitGaussianOrderedCubeTable ColdStartV13.LocalZeroGainBlock
open ColdStartV13.VisitGaussianClockData ColdStartV13.VisitGaussianTerminalStencil ColdStartV13.VisitGaussianPhysicalB
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.RegSpacePathForces
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.VisitArrayConditioning
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel ColdStartV13.CurvatureBridge
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.VisitGaussianLocalMismatch ColdStartV13.VisitGaussianInitialMismatch
open ColdStartV13.VisitCoefficientPhysicalCube ColdStartV13.VisitCoefficientCubeRegularity
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.VisitCoefficientSpareEndpointError ColdStartV13.QuadratureError
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)

theorem finite (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (hsm:C.a*3≤1/8) (x:E)
    (Y Q:Cube C.p→X→Path)
    (hY:∀j y,Y j y=affine r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) y+
      orderedOp r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) (Q j y))
    (hQ:∀j y u,Q j y u=posteriorForce (scaledPotential C.U C.a)
      (width r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) u) (Y j y u))
    (Ψ:ℝ→(E×E)→E×E) (hΨ:∀t∈Icc (0:ℝ) 1,MeasurePreserving (Ψ t) ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E))):
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let P:=table Y r x Ψ
    let D:=fun j z=>actualForce C.frame hr hr1 (x,z) j-table Q r x Ψ j z
    (∀j,MemLp (fun z:E×E=>C.frame.localSolve r hr hr1 x z.1 z.2 j-P j z) 2 Γ) ∧
    (∀j,MemLp (D j) 2 Γ) ∧ (∀j,MemLp (nodeError (r:=r) C.frame x P j) 2 Γ) := by
  intro Γ P D
  let T:=C.frame
  have hYQ(j:Cube C.p):MemLp (P j) 2 Γ ∧ MemLp (table Q r x Ψ j) 2 Γ := by
    let t:=tAt C.p (C.q^2) j
    let θ:=θAt C.p (C.q^2) C.L j
    have hp:=(geometry (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor j).radial_bounds
    have hrad:0<radial t θ:=lt_of_lt_of_le (div_pos (sq_pos_of_pos C.frame.q_pos) (by norm_num)) hp.2.2.1
    have hd:t^2+θ^2<1 := by nlinarith only [hp.1,sq_pos_of_pos hrad]
    obtain ⟨K,hj,hk⟩:=smooth_lip C.hk C.pars.1 hr hr1 hsm C.hU C.hsc C.hlip C.x₀ C.hmode hd (Y j) (Q j) (hY j) (hQ j)
    have hm:=hΨ _ (node_mem_unitInterval ((2^C.p)^2) j.1)
    exact ⟨endpoint_mem (r⁻¹ • x) _ hm _ hj,endpoint_mem (r⁻¹ • x) _ hm _ hk⟩
  obtain ⟨K,hd⟩:=localRight_lipschitz C.p C.q C.L r (LipschitzWith.const (α:=E×E) x)
      (LipschitzWith.prod_fst (α:=E) (β:=E)) (LipschitzWith.prod_snd (α:=E) (β:=E))
  have hS:=solve_lipschitz _ _ (T.local_force_lip hr hr1) (T.local_row r hr hr1) T.local_contract
  have mSol (j:Cube C.p):MemLp (fun z:E×E=>T.localSolve r hr hr1 x z.1 z.2 j) 2 Γ :=
    VisitFreshAutomaticRMS.of_lip ((stdGaussian E).prod (stdGaussian E)) _ ((pi_eval_lipschitz j).comp (hS.comp hd))
  have mRight (j:Cube C.p):MemLp (fun z:E×E=>localRight C.p C.q C.L r x z.1 z.2 j) 2 Γ :=
    VisitFreshAutomaticRMS.of_lip ((stdGaussian E).prod (stdGaussian E)) _ ((pi_eval_lipschitz j).comp hd)
  refine ⟨fun j=>(mSol j).sub (hYQ j).1,fun j=>(fit_mem T hr hr1 x j).sub (hYQ j).2,?_⟩
  intro j
  have eq(F:Cube C.p):forceRef (r:=r) T P F=table Q r x Ψ F:=funext (fun z=>force_table C hr hr1 x Y Q hQ Ψ F z)
  have mF(k:Cube C.p):MemLp (fun z=>localMatrix C.p C.q C.L r j k • forceRef (r:=r) T P k z) 2 Γ := by
    rw [eq];exact (hYQ k).2.const_smul (localMatrix C.p C.q C.L r j k)
  exact ((mRight j).add (memLp_finsetSum (Finset.univ:Finset (Cube C.p)) (fun k _=>mF k))).sub (hYQ j).1
end
end ColdStartV13.VisitCoefficientPhysicalNodes
#print axioms ColdStartV13.VisitCoefficientPhysicalNodes.finite

