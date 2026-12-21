import ColdStartV13.VisitCoefficientTrueNodeSplit
import ColdStartV13.VisitGaussianInteriorTrueForce
import ColdStartV13.VisitCoefficientPhysicalCube
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitGaussianZeroMismatch
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
namespace ColdStartV13.VisitCoefficientInteriorNodeCancel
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
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)


def Wdisc (C:Data d) (r:ℝ) (x:E) (Ψ:ℝ→E×E→E×E) (A:ℝ→ℝ→E→E→E) (j:Cube C.p) (z:E×E) : E:=
  let f:=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)
  let R:=C.q^2
  let F₀:Cube C.p→E:=fun i=>let y:=Ψ (node ((2^C.p)^2) i.1) z
    orderedForce A f r x y.1 y.2 (tAt C.p R i) (θAt C.p R C.L i)
  z.1+∑i,thetaW C.p r (1/2) R C.L (node ((2^C.p)^2) j.1) (node (2^C.p) j.2.1) (node (2^C.p) j.2.2) i • F₀ i

def Gdisc (C:Data d) (r:ℝ) (x:E) (Ψ:ℝ→E×E→E×E) (A:ℝ→ℝ→E→E→E) (j:Cube C.p) (z:E×E) : E:=
  let f:=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)
  let R:=C.q^2
  let F₀:Cube C.p→E:=fun i=>let y:=Ψ (node ((2^C.p)^2) i.1) z
    orderedForce A f r x y.1 y.2 (tAt C.p R i) (θAt C.p R C.L i)
  z.2+∑i,thetaG C.p r (1/2) R C.L (node ((2^C.p)^2) j.1) (node (2^C.p) j.2.2) i • F₀ i

theorem angle_tube (C:Data d) (j:Cube C.p):
    let R:=C.q^2
    let s:=endpoint R
    let b:=(s+1)/2
    let e:=(1-s)/16
    let t:=tAt C.p R j
    let θ:=θAt C.p R C.L j
    0≤t ∧ t<b ∧ |θ|<b ∧ |θ|≤e ∧ t^2+θ^2<1 := by
  intro R s b e t θ
  have H:=geometry (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor j
  obtain ⟨hs,hs1,hss⟩:=H.endpoint_bounds
  have hs':s<1:=by nlinarith only [hss,hs,sq_pos_of_pos H.ratio_pos]
  have hL0:32≤C.L:=by
    change 32≤C.k^2*C.p
    have hm:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 16≤C.k by have:=C.k16;omega) 2) C.p1
    omega
  have hL:(32:ℝ)≤C.L:=by exact_mod_cast hL0
  have he:R^2/(C.L:ℝ)≤e:=calc
       R^2/(C.L:ℝ)≤R^2/32:=div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hL
       _≤e:= by dsimp [e];nlinarith only [hss,sq_nonneg (1-s)]
  have ha:|θ|≤e:=H.angle.trans he
  have ht:t≤s:=H.time_hi
  have hb:e<b:=by dsimp [e,b];linarith only [hs]
  have hd:=H.radial_bounds
  have hrad:0<radial t θ:=lt_of_lt_of_le (div_pos H.ratio_pos (by norm_num)) hd.2.2.1
  exact ⟨H.time_lo,lt_of_le_of_lt ht (by dsimp [b];linarith only [hs']),ha.trans_lt hb,ha,by nlinarith only [hd.1,sq_pos_of_pos hrad]⟩

theorem grid (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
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
    (j:Cube C.p) (z:E×E):
    let R:=C.q^2
    let t:=tAt C.p R j
    let θ:=θAt C.p R C.L j
    let y:=Ψ (node ((2^C.p)^2) j.1) z
    table Q r x Ψ j z = orderedForce A (meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a))
       r x y.1 y.2 t θ ∧
    VisitGaussianLocalMismatch.nodeError (r:=r) C.frame x (table Y r x Ψ) j z=
       (r*t) • (Wdisc C r x Ψ A j z-orderedRead A r x y.1 y.2 t θ)+
       (r*θ) • (Gdisc C r x Ψ A j z-A θ 0 x y.2) := by
  intro R t θ y
  let f:=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)
  let w:Cube C.p→E×E:=fun i=>Ψ (node ((2^C.p)^2) i.1) z
  let G:Cube C.p→E:=fun i=>orderedForce A f r x (w i).1 (w i).2 (tAt C.p R i) (θAt C.p R C.L i)
  have hi (i:Cube C.p) :
       table Y r x Ψ i z=x+(r*tAt C.p R i) • orderedRead A r x (w i).1 (w i).2 (tAt C.p R i) (θAt C.p R C.L i)+
         (r*θAt C.p R C.L i) • A (θAt C.p R C.L i) 0 x (w i).2 ∧ table Q r x Ψ i z=G i := by
    let b:=packed (r⁻¹ • x) (w i).1 (w i).2
    obtain ⟨hti,htb,hθb,hθe,hd⟩:=angle_tube C i
    apply VisitGaussianInteriorTrueForce.center C.hk C.pars.1 hr hr1 hti htb hθb C.hU C.hsc C.hlip C.x₀ C.hmode hd x (w i).1 (w i).2 A hA₀ _ (Y i b) (Q i b) (hY i b) (hQ i b)
    intro τ hτ θ' hθ' a g
    have he': |θ'|≤(1-endpoint (C.q^2))/16 := by
      rcases hθ' with h|h
      · rw [h,abs_zero];exact (abs_nonneg _).trans hθe
      · rw [h];exact hθe
    exact hA τ hτ θ' he' a g
  refine ⟨(hi j).2,?_⟩
  have hF(i:Cube C.p):forceRef (r:=r) C.frame (table Y r x Ψ) i z=G i:=
    (force_table C hr hr1 x Y Q hQ Ψ i z).trans (hi i).2
  unfold VisitGaussianLocalMismatch.nodeError
  simp_rw [hF]
  rw [matrix_split,(hi j).1]
  change x+(r*t) • z.1+(r*θ) • z.2+((r*t) • _+(r*θ) • _)-(x+(r*t) • _+(r*θ) • _)=_
  simp only [Wdisc,Gdisc,smul_sub,smul_add]
  abel

end
end ColdStartV13.VisitCoefficientInteriorNodeCancel
#print axioms ColdStartV13.VisitCoefficientInteriorNodeCancel.angle_tube
#print axioms ColdStartV13.VisitCoefficientInteriorNodeCancel.grid
