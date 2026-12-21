import ColdStartV13.VisitCoefficientLocalCPrecision
import ColdStartV13.VisitClockMarkPolynomial
import ColdStartV13.VisitLocalAugmentedReadoutJets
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
open private ColdStartV13.VisitCoefficients.g_bound from ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitCoefficientAllPortFeedback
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
open ColdStartV13.VisitCoefficientLocalCPrecision ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitClockMarkPolynomial
open ColdStartV13.VisitCoefficientAllClockRows
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)



theorem paid (C:Data d) {r u:ℝ} (hr:0<r) (hr1:r≤1) (hu:u∈Icc (0:ℝ) 1) (dot b term:Bool):
    C.a*(∑j:Cube C.p,|coeff C.p C.q C.L r u dot b term j|)≤1/4 := by
  have h90:90≤C.A:=by have:=C.hA;omega
  obtain ⟨_,hq,hq2,hL,ha,_,_⟩:=scheduled_row_inputs h90 C.k16 rfl C.cut
  have hq':0<C.q:=hq
  have hq2':C.q≤1/2:=hq2
  have hqi:C.q≤1:=hq2'.trans (by norm_num)
  have hentry:8≤112/C.q^4:=by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [pow_le_one₀ hq'.le hqi (n:=4)]
  have cp:(Fintype.card (Cube C.p):ℝ)≤rowBound C.p C.q:=by
    unfold rowBound
    exact le_mul_of_one_le_right (by positivity) ((by norm_num: (1:ℝ)≤8).trans hentry)
  have cent (a:Cube C.p→ℝ) (hh:∀j,|a j|≤112/C.q^4) : C.a*(∑j,|a j|)≤1/4:=
    (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun j _=>hh j)).trans_eq (by simp [rowBound])) C.pars.1.le).trans (frame_price C).2.2
  cases dot
  · cases b
    · cases term
      · change C.a*(∑j,|zeroRowW C.p C.q C.L r u j|)≤_
        rw [zeroRowW_eq]
        exact (mul_le_mul_of_nonneg_left (wrow C hr hr1 hu (show 0∈Icc (0:ℝ) 1 by norm_num) (show (1/2:ℝ)∈Icc 0 1 by constructor <;>norm_num)) C.pars.1.le).trans (frame_price C).2.2
      · exact (mul_le_mul_of_nonneg_left (wrow C hr hr1 hu (show 1∈Icc (0:ℝ) 1 by norm_num) (show (1/2:ℝ)∈Icc 0 1 by constructor <;>norm_num)) C.pars.1.le).trans (frame_price C).2.2
    · change C.a*(∑j,|zeroRowG C.p u j|)≤_
      apply cent;intro j
      have h:=ColdStartV13.VisitCoefficients.g_bound (p:=C.p) hu
      have hm:1≤((2^C.p:ℕ):ℝ):=by exact_mod_cast (Nat.one_le_pow C.p 2 (by decide))
      have hrow:normRow (gRow C.p u)≤16:=h.trans (div_le_self (by norm_num) hm)
      have hpt:=((abs_coordinate_le_row (gRow C.p u) j).trans hrow)
      change |(1/2:ℝ)*(gRow C.p u j)|≤_
      rw [abs_mul,abs_of_pos (by norm_num:0<(1/2:ℝ))]
      exact (by linarith only [hpt] : (1/2:ℝ)*|gRow C.p u j|≤8).trans hentry
  · have eh:coeff C.p C.q C.L r u true b term=actualRates term C.p C.q C.L r u b:=by cases b <;>rfl
    rw [eh]
    obtain ⟨hiq,hvel,hrow⟩:=actual_velocity_prefactors h90 C.k16 rfl C.cut
    have hcard : (Fintype.card (Cube C.p):ℝ)≤896*(C.q⁻¹)^5:=cp.trans hrow
    have hv:velocityScale C.p C.q C.L≤33*(C.q⁻¹)^7:=hvel
    have v0:0≤velocityScale C.p C.q C.L:=by unfold velocityScale;positivity
    have hl (w:ℝ) (hw:w≤(Fintype.card (Cube C.p):ℝ)*velocityScale C.p C.q C.L):w≤29568*(C.q⁻¹)^12:=by
      exact hw.trans ((mul_le_mul hcard hv v0 (by positivity)).trans_eq (by ring))
    have wbound:=hl _ (rates_le term hq' (by linarith only [hL]:0≤(C.L:ℝ)) hr.le hr1 ha hu b)
    have hsmall:C.a≤C.q^29:=pow_le_pow_of_le_one hq'.le hqi (show 29≤C.A by omega)
    have hh:C.a*(29568*(C.q⁻¹)^12)≤(1/4:ℝ):=calc
      _≤C.q^29*(29568*(C.q⁻¹)^12):=mul_le_mul_of_nonneg_right hsmall (by positivity)
      _=29568*C.q^17:=by field_simp
      _≤29568*(1/2:ℝ)^17:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq'.le hq2' _) (by norm_num)
      _≤_:=by norm_num
    exact (mul_le_mul_of_nonneg_left wbound C.pars.1.le).trans hh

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
    (eW eG:ℝ) (heW:0≤eW) (heG:0≤eG)
    (u:ℝ) (hu:u∈Icc (0:ℝ) 1) (dot b term:Bool) (ref:E×E→E) (ePort:ℝ):
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let w:=coeff C.p C.q C.L r u dot b term
    let src:=fun z:E×E=>datum dot b z+(∑j,w j • sample C r x Ψ A j z)-ref z
    let D:=fun z:E×E=>VisitCoefficientAllClockRows.native C.frame hr hr1 x u dot b term z-ref z
    (∀(j:Cube C.p),let t:=node ((2^C.p)^2) j.1;let v:=node (2^C.p) j.2.1;let c:=node (2^C.p) j.2.2
        MemLp (werr C r x Ψ A t v c) 2 Γ ∧ rms Γ (werr C r x Ψ A t v c)≤eW)→
    (∀j,MemLp (gerr C r x Ψ A j) 2 Γ ∧ rms Γ (gerr C r x Ψ A j)≤eG)→
    MemLp src 2 Γ → rms Γ src≤ePort →
    MemLp D 2 Γ ∧ rms Γ D≤ePort+(eW+eG)/3 := by
  intro Γ w src D W G msrc hsrc
  have hF:=solved_from_two C hr hr1 x Y Q hY hQ Ψ A hA₀ hA hpres eW eG heW heG W G
  have he(j:Cube C.p)(z:E×E):table Q r x Ψ j z=sample C r x Ψ A j z:=(grid C hr hr1 x Y Q hY hQ Ψ A hA₀ hA j z).1
  have eQ:table Q r x Ψ=sample C r x Ψ A:=funext (fun j=>funext (he j))
  have ms:MemLp (fun z:E×E=>datum dot b z+(∑j,w j • table Q r x Ψ j z)-ref z) 2 Γ:=by rw [eQ];exact msrc
  have hcost:=VisitCoefficientAllClockRows.error C.frame hr hr1 x u dot b term (table Q r x Ψ) ref Γ ms (fun j=>(hF j).1)
  obtain ⟨hl,hb,hcon⟩:=frame_price C
  let N:=eW+eG
  let R:=rowBound C.p C.q
  let nW:=∑j,|w j|
  have hw:C.a*nW≤1/4:=paid C hr hr1 hu dot b term
  have damp:nW*(C.a*(N/(1-C.a*R)))≤N/3:=by
    have hden:0<1-C.a*R:=by linarith only [show C.a*R≤1/4 from hcon]
    rw [show nW*(C.a*(N/(1-C.a*R)))=(C.a*nW*N)/(1-C.a*R) by ring]
    apply (div_le_iff₀ hden).mpr
    have hN:0≤N:=add_nonneg heW heG
    nlinarith only [mul_le_mul_of_nonneg_right hw hN,mul_le_mul_of_nonneg_right (show C.a*R≤1/4 from hcon) hN]
  refine ⟨hcost.1,hcost.2.trans (add_le_add ?_ ?_)⟩
  · rw [eQ];exact hsrc
  · refine le_trans ?_ damp
    dsimp only [nW];rw [Finset.sum_mul];apply Finset.sum_le_sum;intro j _
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [hl,hb] using (hF j).2
end
end ColdStartV13.VisitCoefficientAllPortFeedback
#print axioms ColdStartV13.VisitCoefficientAllPortFeedback.paid
#print axioms ColdStartV13.VisitCoefficientAllPortFeedback.actual

