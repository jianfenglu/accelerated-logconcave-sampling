import ColdStartV13.VisitGaussianCubeAndFejer
import ColdStartV13.VisitCoefficientPhysicalCube
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitGaussianZeroMismatch
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
namespace ColdStartV13.VisitCoefficientTrueNodeSplit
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
open ColdStartV13.VisitCoefficientPhysicalCube ColdStartV13.ImplicitRowBlockLift ColdStartV13.RegSpaceGainAffineBudget
open ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.VisitCoefficients
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)

theorem affine_endpoint (r t θ:ℝ) (x w g:E) (e:UnitInterval) (he:(e:ℝ)=1):
    affine r t θ (packed x w g) e=r • x+(r*t) • w+(r*θ) • g := by
  change gainAffinePath r (orderedGain t θ) (packed x w g) e=_
  rw [gainAffinePath_apply]
  apply PiLp.ext
  intro k
  simp only [scalarRead_apply,Fintype.sum_option,Fintype.sum_bool]
  norm_num [gainAffineCoefficients,packed,orderedGain,vertRamp,horizRamp,he,PiLp.add_apply,PiLp.smul_apply]
  ring

theorem matrix_split (p:ℕ) (q L r:ℝ) (T:Cube p→E) (j:Cube p) :
    let u:=node ((2^p)^2) j.1
    let v:=node (2^p) j.2.1
    let z:=node (2^p) j.2.2
    ∑i,localMatrix p q L r j i • T i=
      (r*tAt p (q^2) j) • (∑i,thetaW p r (1/2) (q^2) L u v z i • T i)+
      (r*θAt p (q^2) L j) • (∑i,thetaG p r (1/2) (q^2) L u z i • T i) := by
  intro u v z
  simp only [localMatrix,coefficient,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,Finset.smul_sum,smul_smul,Finset.sum_add_distrib,u,v,z]

theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (Y Q:Cube C.p→X→Path)
    (hY:∀j y,Y j y=affine r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) y+
      orderedOp r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) (Q j y))
    (hQ:∀j y u,Q j y u=posteriorForce (scaledPotential C.U C.a)
      (width r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) u) (Y j y u))
    (Ψ:ℝ→(E×E)→E×E) (j:Cube C.p) (z:E×E):
    let R:=C.q^2
    let u:=node ((2^C.p)^2) j.1
    let v:=node (2^C.p) j.2.1
    let c:=node (2^C.p) j.2.2
    let τ:=tAt C.p R j
    let θ:=θAt C.p R C.L j
    let w:=Ψ u z
    let b:=packed (r⁻¹ • x) w.1 w.2
    let Q₀:=fun i=>table Q r x Ψ i z
    let Werr:= (∑ i,thetaW C.p r (1/2) R C.L u v c i • Q₀ i)-(w.1-z.1)
    let Gerr:= (∑ i,thetaG C.p r (1/2) R C.L u c i • Q₀ i)-(w.2-z.2)
    VisitGaussianLocalMismatch.nodeError (r:=r) C.frame x (table Y r x Ψ) j z=
      (r*τ) • Werr+(r*θ) • Gerr-(orderedOp r τ θ (Q j b)) ⟨1,by norm_num⟩ := by
  intro R u v c τ θ w b Q₀ Werr Gerr
  let e:UnitInterval:=⟨1,by norm_num⟩
  have hp:table Y r x Ψ j z=x+(r*τ) • w.1+(r*θ) • w.2+(orderedOp r τ θ (Q j b)) e := by
    change Y j b e=_
    rw [hY j b,ContinuousMap.add_apply]
    change affine r τ θ (packed (r⁻¹ • x) w.1 w.2) e+_=_
    rw [affine_endpoint r τ θ _ _ _ e rfl,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  unfold VisitGaussianLocalMismatch.nodeError
  simp_rw [force_table C hr hr1 x Y Q hQ Ψ]
  rw [matrix_split,hp]
  change x+(r*τ) • z.1+(r*θ) • z.2+(_+_)-_=(r*τ) • Werr+(r*θ) • Gerr-_
  simp only [Werr,Gerr,Q₀,smul_sub]
  abel
/-- The same physical Q along the full two-leg path is retained in both terms;
this is a split of the Volterra operator only, never a substitution of a
different horizontal or vertical trajectory. -/
theorem legs (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (Y Q:Cube C.p→X→Path)
    (hY:∀j y,Y j y=affine r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) y+
      orderedOp r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) (Q j y))
    (hQ:∀j y u,Q j y u=posteriorForce (scaledPotential C.U C.a)
      (width r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) u) (Y j y u))
    (Ψ:ℝ→(E×E)→E×E) (j:Cube C.p) (z:E×E):
    let R:=C.q^2
    let u:=node ((2^C.p)^2) j.1
    let v:=node (2^C.p) j.2.1
    let c:=node (2^C.p) j.2.2
    let τ:=tAt C.p R j
    let θ:=θAt C.p R C.L j
    let w:=Ψ u z
    let b:=packed (r⁻¹ • x) w.1 w.2
    let Q₀:=fun i=>table Q r x Ψ i z
    let Werr:= (∑ i,thetaW C.p r (1/2) R C.L u v c i • Q₀ i)-(w.1-z.1)
    let Gerr:= (∑ i,thetaG C.p r (1/2) R C.L u c i • Q₀ i)-(w.2-z.2)
    VisitGaussianLocalMismatch.nodeError (r:=r) C.frame x (table Y r x Ψ) j z=
      ((r*τ) • Werr-(orderedOp r τ 0 (Q j b)) ⟨1,by norm_num⟩)+
      ((r*θ) • Gerr-θ^2 • (orderedOp r 0 1 (Q j b)) ⟨1,by norm_num⟩) := by
  intro R u v c τ θ w b Q₀ Werr Gerr
  have h:=actual C hr hr1 x Y Q hY hQ Ψ j z
  change VisitGaussianLocalMismatch.nodeError (r:=r) C.frame x (table Y r x Ψ) j z=
      (r*τ) • Werr+(r*θ) • Gerr-(orderedOp r τ θ (Q j b)) ⟨1,by norm_num⟩ at h
  rw [h,orderedOp_poly r τ θ,_root_.add_apply,_root_.smul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply]
  abel

end
end ColdStartV13.VisitCoefficientTrueNodeSplit
#print axioms ColdStartV13.VisitCoefficientTrueNodeSplit.actual

#print axioms ColdStartV13.VisitCoefficientTrueNodeSplit.legs

