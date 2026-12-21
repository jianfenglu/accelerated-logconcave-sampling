import ColdStartV13.VisitCoefficientLightOrbitUnique
import ColdStartV13.VisitCoefficientLocalGPrecision
import ColdStartV13.VisitCoefficientLocalCPrecision
import ColdStartV13.VisitCoefficientScheduledVertical
import ColdStartV13.VisitCoefficientScheduledSparePosition
import ColdStartV13.VisitCoefficientGaussianPrimitive
import ColdStartV13.VisitCoefficientSpareViaPosition
import ColdStartV13.VisitCoefficientSpareEndpointError
import ColdStartV13.VisitCoefficientPhysicalCube
import ColdStartV13.VisitFreshSkewBounds
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitGaussianZeroMismatch
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
open private ColdStartV13.LocalZeroGainClock.value_smooth from ColdStartV13.LocalZeroGainClock
namespace ColdStartV13.VisitCoefficientPhysicalDyadic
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
open ColdStartV13.QuadratureTensor ColdStartV13.ComparisonTableBounds ColdStartV13.LocalZeroGainClock
open ColdStartV13.VisitCoefficientLightOrbitUnique ColdStartV13.VisitCoefficientLocalCPrecision
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitCoefficientLocalGPrecision ColdStartV13.QuadratureError
open scoped ContDiff NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)


def base (C:Data d):ℝ := (2:ℝ)^C.L

theorem list_budget (C:Data d) (i:Root C.p) (b:Prefix C.p C.H):
    let D:=base C
    let r:=radius C.q i.val (List.ofFn b.2)
    2≤D ∧ (d:ℝ)≤D ∧ (C.L:ℝ)≤D ∧ C.q⁻¹≤D ∧ r⁻¹≤D^4 ∧ (C.L:ℝ)/C.q^4≤D^5 := by
  intro D r
  have hA:90≤C.A:=by have:=C.hA;omega
  obtain ⟨_,_,hQ,_,_,_,_⟩:=scheduled_row_inputs hA C.k16 rfl C.cut
  have hq:0<C.q:=C.frame.q_pos
  have hq1:C.q≤1:=hQ.trans (by norm_num)
  have hD₂:2≤D:=by
    change 2≤(2:ℝ)^C.L
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) C.pars.2.2
  have hD:0<D:=by linarith only [hD₂]
  have hL:(C.L:ℝ)≤D:=by
    change (C.L:ℝ)≤(2:ℝ)^C.L
    exact_mod_cast (Nat.lt_two_pow_self (n:=C.L)).le
  have hε:C.q^(C.k/4)=D⁻¹:=Precision.ε₀_dyadic C.k16 rfl
  have heq:D⁻¹≤C.q:=by
    rw [←hε]
    simpa using pow_le_pow_of_le_one hq.le hq1 (show 1≤C.k/4 by have:=C.k16;omega)
  have hqD:C.q⁻¹≤D:=by
    have h:= (inv_le_inv₀ hq (inv_pos.mpr hD)).2 heq
    simpa using h
  have hroot: (1/2:ℝ)≤rootRadius C.p i.val:=by
    have h:=node_mem_unitInterval ((2^C.p)^2) i.val
    change 1/2≤Real.sqrt (1-(node ((2^C.p)^2) i.val/2)^2)
    apply Real.le_sqrt_of_sq_le
    nlinarith only [h.1,h.2,mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  have hlen:2*b.1.val+1≤C.k:=by
    have hb:=b.1.isLt
    change b.1.val<C.k/2-1 at hb
    omega
  have h4: C.k/4*4=C.k:=Nat.div_mul_cancel (Precision.four_dvd C.k16 rfl)
  have hsmall:D⁻¹^4≤r:=calc
     D⁻¹^4=(C.q^(C.k/4))^4:=by rw [hε]
     _=C.q^C.k:=by rw [←pow_mul,h4]
     _≤C.q^(2*b.1.val+1):=pow_le_pow_of_le_one hq.le hq1 hlen
     _=C.q*(C.q^2)^b.1.val:=by rw [pow_succ,pow_mul];ring
     _≤r:=by
       change C.q*(C.q^2)^b.1.val≤rootRadius C.p i.val*(C.q^2)^(List.ofFn b.2).length
       rw [List.length_ofFn]
       exact mul_le_mul_of_nonneg_right (show C.q≤rootRadius C.p i.val from hQ.trans hroot) (by positivity)
  have hr:0<r:=(radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn b.2)).1
  have hrD:r⁻¹≤D^4:=by
    have hh:=(inv_le_inv₀ hr (show 0<D⁻¹^4 by positivity)).2 hsmall
    simpa only [←inv_pow,inv_inv] using hh
  refine ⟨hD₂,dimension C,hL,hqD,hrD,?_⟩
  calc _=(C.L:ℝ)*(C.q⁻¹)^4:=by rw [div_eq_mul_inv,inv_pow]
       _≤D*D^4:=mul_le_mul hL (pow_le_pow_left₀ (by positivity) hqD _) (by positivity) hD.le
       _=D^5:=by ring

end
end ColdStartV13.VisitCoefficientPhysicalDyadic
#print axioms ColdStartV13.VisitCoefficientPhysicalDyadic.list_budget

