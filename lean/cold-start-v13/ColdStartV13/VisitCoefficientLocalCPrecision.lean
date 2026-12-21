import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import ColdStartV13.VisitCoefficientGaussianNodeTransfer
import ColdStartV13.VisitGaussianInitialSignedDonor
import ColdStartV13.VisitCoefficientAllClockRows
import ColdStartV13.VisitCoefficientPhysicalNodes
import ColdStartV13.VisitCoefficientInteriorNodeCancel
import ColdStartV13.VisitGaussianInteriorTrueForce
import ColdStartV13.VisitCoefficientPhysicalCube
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitGaussianZeroMismatch
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
open private ColdStartV13.VisitCoefficients.thetaW_bound from ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitCoefficientLocalCPrecision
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
open ColdStartV13.LocalResidualNodes ColdStartV13.VisitFreshFittedClock ColdStartV13.QuadratureTensor
open ColdStartV13.VisitCoefficientGaussianNodeTransfer ColdStartV13.QuadratureError
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)



def sample (C:Data d) (r:ℝ) (x:E) (Ψ:ℝ→E×E→E×E) (A:ℝ→ℝ→E→E→E) (j:Cube C.p) (z:E×E):E:=
  let y:=Ψ (node ((2^C.p)^2) j.1) z
  orderedForce A (meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)) r x y.1 y.2 (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j)

def werr (C:Data d) (r:ℝ) (x:E) (Ψ:ℝ→E×E→E×E) (A:ℝ→ℝ→E→E→E) (u v c:ℝ) (z:E×E):E:=
  let R:=C.q^2
  let y:=Ψ u z
  z.1+(∑i,thetaW C.p r (1/2) R C.L u v c i • sample C r x Ψ A i z)-orderedRead A r x y.1 y.2 (time C.p R v) (tilt R C.L c)

def gerr (C:Data d) (r:ℝ) (x:E) (Ψ:ℝ→E×E→E×E) (A:ℝ→ℝ→E→E→E) (j:Cube C.p) (z:E×E):E:=
  let R:=C.q^2
  let y:=Ψ (node ((2^C.p)^2) j.1) z
  Gdisc C r x Ψ A j z-A (θAt C.p R C.L j) 0 x y.2

theorem frame_price (C:Data d):
    (C.frame.lip:ℝ)=C.a ∧ (C.frame.localBound:ℝ)=rowBound C.p C.q ∧
    C.a*rowBound C.p C.q≤1/4 := by
  have h90:90≤C.A:=by have:=C.hA;omega
  refine ⟨?_,?_,VisitGaussianInitialFejerPrecision.contraction h90 C.k16 rfl C.cut⟩
  all_goals
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs h90 C.k16 rfl C.cut=hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl

theorem wrow (C:Data d) {r u v c:ℝ} (hr:0<r) (hr1:r≤1) (hu:u∈Icc (0:ℝ) 1) (hv:v∈Icc (0:ℝ) 1) (hc:c∈Icc (0:ℝ) 1):
    (∑j:Cube C.p,|thetaW C.p r (1/2) (C.q^2) C.L u v c j|)≤rowBound C.p C.q := by
  have h90:90≤C.A:=by have:=C.hA;omega
  obtain ⟨_,_,_,_,ha,hM,_⟩:=scheduled_row_inputs h90 C.k16 rfl C.cut
  let L:ℝ:=C.L
  let M:=Real.sqrt (↑(2^C.p:ℕ):ℝ)
  let R:=C.q^2
  have hl:2≤L:=C.frame.L_floor
  have hR:0<R:=sq_pos_of_pos C.frame.q_pos
  have hR1:R≤1:=C.frame.q_ceil.trans (by norm_num)
  have hM':L^3≤M:=hM
  have h1:L≤M:=by have hh:=pow_le_pow_right₀ (show 1≤L by linarith only [hl]) (show 1≤3 by decide);simp only [pow_one] at hh;exact hh.trans hM'
  have h2:L^2≤M:=(pow_le_pow_right₀ (show 1≤L by linarith only [hl]) (show 2≤3 by decide)).trans hM'
  have hMp:0<M:=lt_of_lt_of_le (by norm_num) (hl.trans h1)
  have ht:=ColdStartV13.VisitCoefficients.thetaW_bound hr.le (show (0:ℝ)≤1/2 by norm_num) hR (by linarith only [hl]:0<L) ha hu hv hc
  have ht':normRow (thetaW C.p r (1/2) R L u v c)≤r*(24*L/M)+((1/2:ℝ)/(R^2/L))*(16*L/M):=ht
  have e1:r*(24*L/M)≤24:=by
    apply (mul_le_mul_of_nonneg_right hr1 (by positivity : 0≤24*L/M)).trans
    rw [one_mul];apply (div_le_iff₀ hMp).2;linarith only [h1]
  have e2:((1/2:ℝ)/(R^2/L))*(16*L/M)≤8/R^2:=by
    have hm:0<L:=by linarith only [hl]
    calc _=8*L^2/M/R^2:=by field_simp;ring
         _≤8/R^2:=by apply div_le_div_of_nonneg_right _ (sq_nonneg _);apply (div_le_iff₀ hMp).2;linarith only [h2]
  have e3:24+8/R^2≤112/C.q^4:=by
    have he:R^2=C.q^4:=by dsimp [R];ring
    rw [←he];field_simp; nlinarith only [pow_le_one₀ hR.le hR1 (n:=2)]
  have hj (j:Cube C.p):|thetaW C.p r (1/2) R L u v c j|≤112/C.q^4:=(abs_coordinate_le_row _ _).trans (ht'.trans ((add_le_add e1 e2).trans e3))
  exact (Finset.sum_le_sum (fun j _=>hj j)).trans_eq (by simp [rowBound])

theorem damp {a W R v:ℝ} (ha:0≤a) (hw:W≤R) (hv:0≤v) (hc:a*R≤1/4):
    W*(a*(v/(1-a*R)))≤v/3 := by
  have hden:0<1-a*R:=by linarith only [hc]
  rw [show W*(a*(v/(1-a*R)))=(a*W*v)/(1-a*R) by ring]
  apply (div_le_iff₀ hden).mpr
  have hmul:a*W≤1/4:=(mul_le_mul_of_nonneg_left hw ha).trans hc
  nlinarith only [mul_le_mul_of_nonneg_right hmul hv,mul_le_mul_of_nonneg_right hc hv]

theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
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
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let s:=endpoint (C.q^2)
    (∀u∈Icc (0:ℝ) 1,∀v∈Icc (0:ℝ) 1,∀c∈Icc (0:ℝ) 1,
      MemLp (werr C r x Ψ A u v c) 2 Γ ∧ rms Γ (werr C r x Ψ A u v c)≤eW)→
    (∀j,MemLp (gerr C r x Ψ A j) 2 Γ ∧ rms Γ (gerr C r x Ψ A j)≤eG)→
    ∀u∈Icc (0:ℝ) 1,let D:=fun z:E×E=>fittedC C.frame hr hr1 u (x,z)-A s 0 x (Ψ u z).1
      MemLp D 2 Γ ∧ rms Γ D≤eW+(eW+eG)/3 := by
  intro Γ s W G u hu D
  obtain ⟨hl,hb,hcon⟩:=frame_price C
  have hnode(j:Cube C.p):=W _ (node_mem_unitInterval ((2^C.p)^2) j.1) _ (node_mem_unitInterval (2^C.p) j.2.1) _ (node_mem_unitInterval (2^C.p) j.2.2)
  have hF:=solved_from_two C hr hr1 x Y Q hY hQ Ψ A hA₀ hA hpres eW eG heW heG hnode G
  let w:=thetaW C.p r (1/2) (C.q^2) C.L u 1 (1/2)
  let ref:=fun z:E×E=>A s 0 x (Ψ u z).1
  let E₀:=fun z:E×E=>z.1+(∑j,w j • table Q r x Ψ j z)-ref z
  have he(j:Cube C.p)(z:E×E):table Q r x Ψ j z=sample C r x Ψ A j z:=(grid C hr hr1 x Y Q hY hQ Ψ A hA₀ hA j z).1
  have ee:E₀=werr C r x Ψ A u 1 (1/2):=by
    funext z
    simp only [E₀,werr,w,he,time_one,tilt,sub_self,mul_zero,orderedRead,shiftedCenter,zero_smul,add_zero,ref,s]
  have ef:=W u hu 1 (by constructor <;>norm_num) (1/2) (by constructor <;>norm_num)
  rw [←ee] at ef
  have hcost:=VisitCoefficientAllClockRows.error C.frame hr hr1 x u false false true (table Q r x Ψ) ref Γ ef.1 (fun j=>(hF j).1)
  refine ⟨hcost.1,hcost.2.trans ?_⟩
  change rms Γ E₀+(∑j,|w j| *rms Γ (fun z:E×E=>actualForce C.frame hr hr1 (x,z) j-table Q r x Ψ j z))≤_
  apply add_le_add ef.2
  have hh:=damp C.pars.1.le (wrow C (v:=1) (c:=1/2) hr hr1 hu (by constructor <;>norm_num) (by constructor <;>norm_num)) (add_nonneg heW heG) hcon
  refine le_trans ?_ hh
  rw [Finset.sum_mul];apply Finset.sum_le_sum;intro j _
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [hl,hb] using (hF j).2

end
end ColdStartV13.VisitCoefficientLocalCPrecision
#print axioms ColdStartV13.VisitCoefficientLocalCPrecision.wrow
#print axioms ColdStartV13.VisitCoefficientLocalCPrecision.actual

