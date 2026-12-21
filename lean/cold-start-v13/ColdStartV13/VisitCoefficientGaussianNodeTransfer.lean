import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import ColdStartV13.VisitCoefficientPhysicalNodes
import ColdStartV13.VisitCoefficientInteriorNodeCancel
import ColdStartV13.VisitGaussianInteriorTrueForce
import ColdStartV13.VisitCoefficientPhysicalCube
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitGaussianZeroMismatch
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
namespace ColdStartV13.VisitCoefficientGaussianNodeTransfer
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
open ColdStartV13.VisitCoefficientTrueNodeSplit ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow
open ColdStartV13.VisitCoefficientInteriorNodeCancel
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)



theorem native (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E):
    let R:=C.q^2
    let s:=endpoint R
    let F:=scaledPotential C.U C.a
    let μ:=gibbs F
    let f:=meanForce μ F
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    ∃Y Q:Cube C.p→X→Path,
    (∀j y,Y j y=affine r (tAt C.p R j) (θAt C.p R C.L j) y+orderedOp r (tAt C.p R j) (θAt C.p R C.L j) (Q j y)) ∧
    (∀j y u,Q j y u=posteriorForce F (width r (tAt C.p R j) (θAt C.p R C.L j) u) (Y j y u)) ∧
    ∃A:ℝ→ℝ→E→E→E, (∀θ y w,A 0 θ y w=w) ∧
      ContDiffOn ℝ 1 (fun p:AngleState E=>A p.1 p.2.1 p.2.2.1 p.2.2.2) (Ioo (-(s+1)/2) ((s+1)/2) ×ˢ univ) ∧
      (∀t∈Icc (0:ℝ) s,∀θ y w,A t (-θ) y w=A t θ y w) ∧
      (∀t∈Ioo (-(s+1)/2) ((s+1)/2),∀θ,|θ|≤(1-s)/16→∀y w,HasDerivAt (fun v=>A v θ y w)
         (-r • f (r*Real.sqrt (1-t^2-θ^2)) (y+(r*t) • A t θ y w)) t) ∧
    ∃φ:E≃E,(∀w,φ w=A s 0 x w) ∧ ContDiff ℝ 1 φ ∧ ContDiff ℝ 1 φ.symm ∧
      let K:=fun w g=>fderiv ℝ (fun y=>A s 0 y w) x g
      let H:=fun w=>f r x-GainSkewScalar.axisForce μ F r x s (φ w)
      ∃Ψ:ℝ→E×E→E×E,(∀z,Ψ 0 z=z) ∧
      (∀u∈Icc (0:ℝ) 1,MeasurePreserving (Ψ u) Γ Γ ∧
         ∀z,HasDerivAt (fun t=>Ψ t z) ((1/2:ℝ) • (-(fderiv ℝ φ.symm (φ (Ψ u z).1) (K (Ψ u z).1 (Ψ u z).2)),H (Ψ u z).1)) u) ∧
      ∀(j:Cube C.p) (z:E×E),let y:=Ψ (node ((2^C.p)^2) j.1) z
      let t:=tAt C.p R j
      let θ:=θAt C.p R C.L j
      table Q r x Ψ j z = orderedForce A f r x y.1 y.2 t θ ∧
      VisitGaussianLocalMismatch.nodeError (r:=r) C.frame x (table Y r x Ψ) j z=
        (r*t) • (Wdisc C r x Ψ A j z-orderedRead A r x y.1 y.2 t θ)+
        (r*θ) • (Gdisc C r x Ψ A j z-A θ 0 x y.2) := by
  intro R s F μ f Γ
  have h90:90≤C.A:=by have:=C.hA;omega
  obtain ⟨_,_,hqh,_⟩:=scheduled_row_inputs h90 C.k16 rfl C.cut
  have hq':0<C.q:=C.frame.q_pos
  have hq'':C.q≤1/2:=hqh
  have qa:C.a≤C.q^5:=pow_le_pow_of_le_one hq'.le (hq''.trans (by norm_num)) (show 5≤C.A by omega)
  have hsm:C.a*3≤1/8:=by
    have e:C.a≤(1/2:ℝ)^5:=qa.trans (pow_le_pow_left₀ hq'.le hq'' _)
    norm_num at e;linarith
  have hR:0<R:=sq_pos_of_pos C.frame.q_pos
  have hg:=C.frame.q_ceil
  have ht:0<1-R^2:=by nlinarith only [mul_self_le_mul_self hR.le hg]
  have hs:0<s:=sqrt_pos.mpr ht
  have hs1:s<1:=by nlinarith only [show s^2=1-R^2 from Real.sq_sqrt ht.le,sq_pos_of_pos hR,hs]
  choose Y Q hY hQ using (fun j:Cube C.p=>VisitGaussianOrderedCubeTable.solve C.hk C.pars.1 hr hr1 hsm C.hU C.hsc C.hlip C.x₀ C.hmode (angle_tube C j).2.2.2.2)
  obtain ⟨A,hA₀,hAC,hEven,_,hAt,φ,he,hφ,hφi,Ψ,h0,H⟩:=VisitGaussianCommonActualAngle.actual C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode hs hs1 x (1/2:ℝ)
  refine ⟨Y,Q,hY,hQ,A,hA₀,?_,hEven,?_,φ,he,hφ,hφi,Ψ,h0,H,?_⟩
  · simpa only [neg_div] using hAC
  · simpa only [neg_div] using hAt
  · intro j z
    exact grid C hr hr1 x Y Q hY hQ Ψ A hA₀ hAt j z

theorem solved_from_two (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
    (Y Q:Cube C.p→X→Path)
    (hY:∀j y,Y j y=affine r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) y+
      orderedOp r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) (Q j y))
    (hQ:∀j y u,Q j y u=posteriorForce (scaledPotential C.U C.a)
      (width r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) u) (Y j y u))
    (Ψ:ℝ→E×E→E×E) (A:ℝ→ℝ→E→E→E) (hA₀:∀θ y w,A 0 θ y w=w)
    (hA:let s:=endpoint (C.q^2);let b:=(s+1)/2;let e:=(1-s)/16
        ∀t∈Ioo (-b) b,∀θ,|θ|≤e→∀y w,HasDerivAt (fun v=>A v θ y w)
          (-r • meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)
            (r*Real.sqrt (1-t^2-θ^2)) (y+(r*t) • A t θ y w)) t)
    (hpres:∀u∈Icc (0:ℝ) 1,MeasurePreserving (Ψ u) ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)))
    (eW eG:ℝ) (heW:0≤eW) (heG:0≤eG):
    let R:=C.q^2
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let DW:=fun (j:Cube C.p) (z:E×E)=>let y:=Ψ (node ((2^C.p)^2) j.1) z
      Wdisc C r x Ψ A j z-orderedRead A r x y.1 y.2 (tAt C.p R j) (θAt C.p R C.L j)
    let DG:=fun (j:Cube C.p) (z:E×E)=>let y:=Ψ (node ((2^C.p)^2) j.1) z
      Gdisc C r x Ψ A j z-A (θAt C.p R C.L j) 0 x y.2
    let DF:=fun (j:Cube C.p) (z:E×E)=>actualForce C.frame hr hr1 (x,z) j-table Q r x Ψ j z
    (∀j,MemLp (DW j) 2 Γ ∧ rms Γ (DW j)≤eW)→
    (∀j,MemLp (DG j) 2 Γ ∧ rms Γ (DG j)≤eG)→
    ∀j,MemLp (DF j) 2 Γ ∧
      rms Γ (DF j)≤(C.frame.lip:ℝ)*((eW+eG)/(1-(C.frame.lip:ℝ)*C.frame.localBound)) := by
  intro R Γ DW DG DF W G
  have h90:90≤C.A:=by have:=C.hA;omega
  obtain ⟨_,_,hqh,_⟩:=scheduled_row_inputs h90 C.k16 rfl C.cut
  have hq':0<C.q:=C.frame.q_pos
  have hq'':C.q≤1/2:=hqh
  have qa:C.a≤C.q^5:=pow_le_pow_of_le_one hq'.le (hq''.trans (by norm_num)) (show 5≤C.A by omega)
  have hsm:C.a*3≤1/8:=by
    have e:C.a≤(1/2:ℝ)^5:=qa.trans (pow_le_pow_left₀ hq'.le hq'' _)
    norm_num at e;linarith
  obtain ⟨mSol,mQ,mNode⟩:=VisitCoefficientPhysicalNodes.finite C hr hr1 hsm x Y Q hY hQ Ψ hpres
  have bnd (j:Cube C.p):rms Γ (VisitGaussianLocalMismatch.nodeError (r:=r) C.frame x (table Y r x Ψ) j)≤eW+eG := by
    let t:=tAt C.p R j
    let θ:=θAt C.p R C.L j
    have hj:(VisitGaussianLocalMismatch.nodeError (r:=r) C.frame x (table Y r x Ψ) j)=(r*t) • DW j+(r*θ) • DG j:=funext (fun z=>(grid C hr hr1 x Y Q hY hQ Ψ A hA₀ hA j z).2)
    rw [hj]
    change lpNorm ((r*t) • DW j+(r*θ) • DG j) 2 Γ≤_
    have h:=(lpNorm_add_le (g:=(r*θ) • DG j) ((W j).1.const_smul (r*t)) (by norm_num))
    rw [lpNorm_const_smul,lpNorm_const_smul] at h
    change _≤|r*t| *rms Γ (DW j)+|r*θ| *rms Γ (DG j) at h
    have hgeom:=geometry (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor j
    have ht:t≤1:=hgeom.time_hi.trans (endpoint_le_one _)
    have ht':|r*t|≤1:=by rw [abs_mul,abs_of_pos hr,abs_of_nonneg hgeom.time_lo];exact (mul_le_of_le_one_right hr.le ht).trans hr1
    have hθ:|θ|≤1:=by
      have hθe:|θ|≤(1-endpoint R)/16:=(angle_tube C j).2.2.2.1
      have hp:0≤endpoint R:=Real.sqrt_nonneg _
      linarith only [hθe,hp]
    have hθ':|r*θ|≤1:=by rw [abs_mul,abs_of_pos hr];exact (mul_le_of_le_one_right hr.le hθ).trans hr1
    exact h.trans (add_le_add ((mul_le_of_le_one_left ENNReal.toReal_nonneg ht').trans (W j).2)
                             ((mul_le_of_le_one_left ENNReal.toReal_nonneg hθ').trans (G j).2))
  exact fun j=>⟨mQ j,VisitCoefficientPhysicalCube.coupled C hr hr1 x Y Q hQ Ψ Γ (eW+eG) (add_nonneg heW heG) mSol mQ mNode bnd j⟩

end
end ColdStartV13.VisitCoefficientGaussianNodeTransfer
#print axioms ColdStartV13.VisitCoefficientGaussianNodeTransfer.native
#print axioms ColdStartV13.VisitCoefficientGaussianNodeTransfer.solved_from_two

