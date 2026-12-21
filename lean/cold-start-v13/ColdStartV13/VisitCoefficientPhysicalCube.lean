import ColdStartV13.VisitGaussianCubeAndFejer
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitGaussianZeroMismatch
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
namespace ColdStartV13.VisitCoefficientPhysicalCube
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
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)

theorem width_endpoint (r t θ:ℝ) :
    width r t θ ⟨1,by norm_num⟩=r*radial t θ := by
  norm_num [width,orderedGain,vertRamp,horizRamp,radial]

theorem native_force (C:Data d) (s:ℝ) :
    C.frame.force s=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) s := by
  have hA:90≤C.A:=by have:=C.hA;omega
  unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame
  generalize scheduled_row_inputs hA C.k16 rfl C.cut = hD
  rcases hD with ⟨_,_,_,_,_,_,_⟩
  rfl

theorem force_table (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
    (Y Q:Cube C.p→X→Path)
    (hQ:∀j y u,Q j y u=posteriorForce (scaledPotential C.U C.a)
      (width r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) u) (Y j y u))
    (Ψ:ℝ→(E×E)→E×E) (j:Cube C.p) (z:E×E):
    forceRef (r:=r) C.frame (table Y r x Ψ) j z=table Q r x Ψ j z := by
  let t:=tAt C.p (C.q^2) j
  let θ:=θAt C.p (C.q^2) C.L j
  let y:=Ψ (node ((2^C.p)^2) j.1) z
  let b:=packed (r⁻¹ • x) y.1 y.2
  have hp := (geometry (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor j).radial_bounds
  have hrad:0<radial t θ:=lt_of_lt_of_le (div_pos (sq_pos_of_pos C.frame.q_pos) (by norm_num)) hp.2.2.1
  have hd:t^2+θ^2<1 := by nlinarith only [hp.1,sq_pos_of_pos hrad]
  have h:=ColdStartV13.VisitGaussianScalarEndpoints.force_actual C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode hd (Y j b) (Q j b) (hQ j b) ⟨1,by norm_num⟩
  change C.frame.force (r*radial t θ) (Y j b ⟨1,by norm_num⟩)=Q j b ⟨1,by norm_num⟩
  rw [native_force]
  simpa only [width_endpoint] using h.symm

theorem coupled (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
    (Y Q:Cube C.p→X→Path)
    (hQ:∀j y u,Q j y u=posteriorForce (scaledPotential C.U C.a)
      (width r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) u) (Y j y u))
    (Ψ:ℝ→(E×E)→E×E) (μ:Measure (E×E)) (e:ℝ) (he:0≤e):
    let P:=table Y r x Ψ
    let H:=fun j z=>actualForce C.frame hr hr1 (x,z) j-table Q r x Ψ j z
    (∀j,MemLp (fun z:E×E=>C.frame.localSolve r hr hr1 x z.1 z.2 j-P j z) 2 μ)→
    (∀j,MemLp (H j) 2 μ)→(∀j,MemLp (nodeError (r:=r) C.frame x P j) 2 μ)→
    (∀j,VisitGaussianInitialMismatch.rms μ (nodeError (r:=r) C.frame x P j)≤e)→
    ∀j,VisitGaussianInitialMismatch.rms μ (H j)≤(C.frame.lip:ℝ)*(e/(1-(C.frame.lip:ℝ)*C.frame.localBound)) := by
  intro P H md mq mr hres
  have eq:qdelta C.frame hr hr1 x P=H:=by
    funext j z
    exact congrArg (fun b=>actualForce C.frame hr hr1 (x,z) j-b) (force_table C hr hr1 x Y Q hQ Ψ j z)
  rw [←eq] at mq ⊢
  exact local_node C.frame hr hr1 x P μ e he md mq mr hres
end
end ColdStartV13.VisitCoefficientPhysicalCube
#print axioms ColdStartV13.VisitCoefficientPhysicalCube.force_table
#print axioms ColdStartV13.VisitCoefficientPhysicalCube.coupled

