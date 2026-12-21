import ColdStartV13.VisitCoefficientSpareViaPosition
import ColdStartV13.VisitCoefficientSpareEndpointError
import ColdStartV13.VisitCoefficientPhysicalCube
import ColdStartV13.VisitFreshSkewBounds
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitGaussianZeroMismatch
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
namespace ColdStartV13.VisitCoefficientScheduledSparePosition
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
open ColdStartV13.VisitCoefficientPhysicalCube ColdStartV13.VisitCoefficientSpareEndpointError
open ColdStartV13.GainSkewScalar ColdStartV13.GainActualForwardClock ColdStartV13.VisitClockCancellation
open ColdStartV13.LocalResidualNodes ColdStartV13.VisitCoefficients ColdStartV13.VisitFreshFittedClock
open ColdStartV13.VisitCoefficientSpareViaPosition ColdStartV13.QuadratureError
open ColdStartV13.VisitGaussianInitialMismatch
open scoped ContDiff NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)


theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (B:ℕ) (hB:B+3≤C.A)
    (hd:(d:ℝ)≤(2:ℝ)^C.L):
    let R:=C.q^2
    let s:=endpoint R
    let F:=scaledPotential C.U C.a
    let μ:=gibbs F
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let ε₀:=((2:ℝ)^C.L)⁻¹
    ∃ Y Q:Cube C.p→X→Path,
      (∀j y,Y j y=affine r (tAt C.p R j) (θAt C.p R C.L j) y+orderedOp r (tAt C.p R j) (θAt C.p R C.L j) (Q j y)) ∧
      (∀j y u,Q j y u=posteriorForce F (width r (tAt C.p R j) (θAt C.p R C.L j) u) (Y j y u)) ∧
      ∃ S:(E×E)→ℝ→E, ∃ φ:E≃E, (∀w,φ w=S (x,w) s) ∧
      (∀y,S y 0=y.2 ∧ ∀v∈Icc 0 s,HasDerivWithinAt (S y) (-r • axisForce μ F r y.1 v (S y v)) (Icc 0 s) v) ∧
      let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) s) x))
      let V:=fun z:E×E=>(1/2:ℝ) • (M z.1 z.2,meanForce μ F r x-axisForce μ F r x s (φ z.1))
      ∃ Ψ:ℝ→(E×E)→E×E,(∀ z,Ψ 0 z=z) ∧
        ∀u∈Icc (0:ℝ) 1,MeasurePreserving (Ψ u) Γ Γ ∧ (∀z,HasDerivAt (fun t=>Ψ t z) (V (Ψ u z)) u) ∧
        let Rφ:=fun v (z:E×E)=>meanForce μ F r x-axisForce μ F r x s (φ (Ψ v z).1)
        let D:=fun z=>deriv (fun v=>clock true true C.frame hr hr1 x v z) u-(1/2:ℝ) • Rφ u z
        let δC:=fun (i:Clock C.p) z=>fittedC C.frame hr hr1 (node ((2^C.p)^2) i) (x,z)-φ (Ψ (node ((2^C.p)^2) i) z).1
        MemLp D 2 Γ ∧ rms Γ D≤sqrt (ε₀^B)+
         (C.a*(r*s))*(∑i:Clock C.p,|(1/2:ℝ)*value ((2^C.p)^2) u i| *rms Γ (δC i)) := by
  intro R s F μ Γ ε₀
  have hA:128≤C.A:=by have:=C.hA;omega
  have h90:90≤C.A:=by omega
  obtain ⟨_,hq,hQ,_⟩:=scheduled_row_inputs h90 C.k16 rfl C.cut
  have hq':0<C.q:=C.frame.q_pos
  have hq'':C.q≤1/2:=hQ
  have qa:C.a≤C.q^5:=pow_le_pow_of_le_one hq'.le (hq''.trans (by norm_num)) (show 5≤C.A by omega)
  have hsm:C.a*3≤1/8:=by
    have e:C.a≤(1/2:ℝ)^5:=qa.trans (pow_le_pow_left₀ hq'.le hq'' _)
    norm_num at e;linarith
  have hg:=C.frame.q_ceil
  have hp:0<R:=sq_pos_of_pos hq'
  have hr0:0<1-R^2:=by nlinarith only [mul_self_le_mul_self hp.le hg]
  have hs:0<s:=sqrt_pos.mpr hr0
  have hss:s^2=1-R^2:=Real.sq_sqrt hr0.le
  have hs1:s<1:=by nlinarith only [hss,sq_pos_of_pos hp,hs]
  have hsmall:C.a*(r*s)^2≤1/8:=by
    exact (mul_le_of_le_one_right C.pars.1.le (pow_le_one₀ (mul_nonneg hr.le hs.le) ((mul_le_of_le_one_right hr.le hs1.le).trans hr1))).trans (by linarith only [hsm,C.pars.1])
  have grade:|(1/2:ℝ)| *C.a*r≤(sqrt (1-s^2)/2)^2:=by
    have hsr:sqrt (1-s^2)=R:=by rw [hss,sub_sub_cancel,sqrt_sq hp.le]
    rw [hsr,abs_of_pos (by norm_num)]
    have hq5:C.q^5≤C.q^4*(1/2):=by rw [pow_succ];exact mul_le_mul_of_nonneg_left hq'' (by positivity)
    have he:=mul_le_of_le_one_right C.pars.1.le hr1
    change (1/2:ℝ)*C.a*r≤(C.q^2/2)^2
    nlinarith only [he,qa,hq5]
  have hL:12≤C.L:=by change 12≤C.k^2*C.p;have:=C.k16;have:=C.p1;nlinarith only [Nat.mul_le_mul (Nat.pow_le_pow_left (show 16≤C.k by omega) 2) C.p1]
  have hm:2^C.p=C.k^C.A:=by change 2^(C.s*C.A)=(2^C.s)^C.A;rw [pow_mul]
  obtain ⟨Y,Q,hY,hQ,S,φ,he,hS,Ψ,h0,H⟩:=VisitCoefficientSpareEndpointError.physical C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode hp hg hs hs1 hsmall x (by linarith only [hsm,C.pars.1]) grade hsm C.k C.A C.L C.p B (by have:=C.k16;omega) hA hB hL (Precision.bits_le C.k16 rfl C.cut) hm C.p1 (by simpa using hd)
  refine ⟨Y,Q,hY,hQ,S,φ,he,hS,Ψ,h0,?_⟩
  intro u hu
  have h:=H u hu
  refine ⟨h.1,h.2.1,?_⟩
  intro Rφ D δC
  have hh:=h.2.2 C.q C.L C.frame
  have hφ:=(VisitFreshSkewBounds.native C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode hs hs1 S hS x φ he).2.1
  refine ⟨hh.1,hh.2.trans ?_⟩
  apply add_le_add_right
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum;intro i _
  have hi:=node_mem_unitInterval ((2^C.p)^2) (i:ℕ)
  have hprice:=(pair_price C C.p1 hr hr1 x i φ hφ _ (H _ hi).1).2.2
  let k:=|(1/2:ℝ)*value ((2^C.p)^2) u i|
  change k*rms Γ (fun z=>qPair C hr hr1 x i φ (Ψ (node ((2^C.p)^2) i) z) z)≤(C.a*(r*s))*(k*rms Γ (δC i))
  exact (mul_le_mul_of_nonneg_left hprice (abs_nonneg _)).trans_eq (by ring)
end
end ColdStartV13.VisitCoefficientScheduledSparePosition
#print axioms ColdStartV13.VisitCoefficientScheduledSparePosition.actual

