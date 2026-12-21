import ColdStartV13.VisitCoefficientPhysicalDyadic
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
namespace ColdStartV13.VisitCoefficientAnalyticAbsorption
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
open ColdStartV13.VisitCoefficientPhysicalDyadic
open scoped ContDiff NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)


theorem actual (C:Data d) (i:Root C.p) (b:Prefix C.p C.H) (B:ℕ) (BV BS:ℝ) (hV:0≤BV) (hS:0≤BS):
    let D:=base C
    let r:=radius C.q i.val (List.ofFn b.2)
    let R:=C.q^2
    let ψ:=R^2/(C.L:ℝ)
    let eW:=3*r*(C.L:ℝ)*BV+((1/2:ℝ)/ψ)*(C.L:ℝ)*BS
    let eG:=2*((1/2:ℝ)+r*ψ)*BV
    BV≤D⁻¹^(B+8)→BS≤D⁻¹^(B+8)→
    eW≤D⁻¹^B ∧ eG≤D⁻¹^B ∧ eW+(eW+eG)/3≤2*D⁻¹^B := by
  intro D r R ψ eW eG Hv Hs
  obtain ⟨h2,_,hL,_,_,hψ⟩:=list_budget C i b
  have hD:0<D:=lt_of_lt_of_le (by norm_num) h2
  have h1:1≤D:=(by norm_num: (1:ℝ)≤2).trans h2
  have er:0<r∧r≤1:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn b.2)
  have hq:C.q^2≤(1:ℝ):=C.frame.q_ceil.trans (by norm_num)
  have eR:0<R:=sq_pos_of_pos C.frame.q_pos
  have eL:1≤(C.L:ℝ):=by exact_mod_cast C.pars.2.2
  have eψ:0<ψ:=by dsimp [ψ];positivity
  have eψ1:ψ≤1:=by
    apply (div_le_one (lt_of_lt_of_le (by norm_num) eL)).2
    exact (pow_le_one₀ eR.le hq (n:=2)).trans eL
  have iψ:ψ⁻¹≤D^5:=by
    dsimp only [ψ,R]
    simpa only [inv_div,←pow_mul,show 2*2=4 by decide] using hψ
  let e:=D⁻¹^(B+8)
  have e0:0≤e:=pow_nonneg (inv_nonneg.mpr hD.le) _
  have D6:D≤D^6:=by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1≤6 by decide)
  have H1:3*r*C.L*BV≤3*D*e:=mul_le_mul (mul_le_mul (mul_le_of_le_one_right (by norm_num:0≤(3:ℝ)) er.2) hL (Nat.cast_nonneg _) (by norm_num)) Hv hV (by positivity)
  have H2:((1/2:ℝ)/ψ)*(C.L:ℝ)*BS≤D^6*e:=by
    have sl:(1/2:ℝ)/ψ≤D^5:=by
      rw [div_eq_mul_inv]
      exact (mul_le_of_le_one_left (inv_nonneg.mpr eψ.le) (by norm_num)).trans iψ
    have hh:=mul_le_mul sl hL (Nat.cast_nonneg _) (pow_nonneg hD.le _)
    rw [←pow_succ] at hh
    exact mul_le_mul hh Hs hS (by positivity)
  have cancel:D^8*e=D⁻¹^B:=by dsimp [e];rw [pow_add,inv_pow];field_simp
  have hW:eW≤D⁻¹^B:=by
    apply (add_le_add H1 H2).trans
    rw [←cancel,←add_mul]
    apply mul_le_mul_of_nonneg_right _ e0
    have h4:(4:ℝ)≤D^2:=by nlinarith only [sq_nonneg (D-2),h2]
    calc 3*D+D^6≤4*D^6:=by linarith only [D6]
         _≤D^2*D^6:=mul_le_mul_of_nonneg_right h4 (by positivity)
         _=D^8:=by ring
  have hG:eG≤D⁻¹^B:=by
    have hh:r*ψ≤1:=(mul_le_of_le_one_right er.1.le eψ1).trans er.2
    have hh':2*((1/2:ℝ)+r*ψ)≤4:=by linarith only [hh]
    have h4:4≤D^8:=by
      have hn:4≤D^2:=by nlinarith only [sq_nonneg (D-2),h2]
      exact hn.trans (pow_le_pow_right₀ h1 (by decide : 2≤8))
    exact (mul_le_mul (hh'.trans h4) Hv hV (pow_nonneg hD.le _)).trans_eq cancel
  exact ⟨hW,hG,by linarith only [hW,hG,pow_nonneg (inv_nonneg.mpr hD.le) B]⟩
end
end ColdStartV13.VisitCoefficientAnalyticAbsorption
#print axioms ColdStartV13.VisitCoefficientAnalyticAbsorption.actual

