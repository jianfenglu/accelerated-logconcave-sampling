import ColdStartV13.VisitCoefficientSpareEndpointError
import ColdStartV13.VisitCoefficientPhysicalCube
import ColdStartV13.VisitFreshSkewBounds
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitGaussianZeroMismatch
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
namespace ColdStartV13.VisitCoefficientSpareViaPosition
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
open scoped ContDiff NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)


def qPair (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (i:Clock C.p) (φ:E≃E) (w z:E×E) :=
  let F:=scaledPotential C.U C.a
  let μ:=gibbs F
  actualForce C.frame hr hr1 (x,z) (startIndex i)-actualForce C.frame hr hr1 (x,z) (outIndex i)-
    (meanForce μ F r x-axisForce μ F r x (endpoint (C.q^2)) (φ w.1))

theorem genuine_pair (C:Data d) (hp:1≤C.p) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (i:Clock C.p) (φ:E≃E) (w z:E×E) :
    let s:=endpoint (C.q^2)
    let F:=scaledPotential C.U C.a
    let μ:=gibbs F
    let B:=fittedC C.frame hr hr1 (node ((2^C.p)^2) i) (x,z)
    qPair C hr hr1 x i φ w z=axisForce μ F r x s (φ w.1)-axisForce μ F r x s B := by
  intro s F μ B
  have hq:=C.frame.q_ceil
  have haux : 0≤1-(C.q^2)^2 := by nlinarith only [mul_self_le_mul_self (sq_nonneg C.q) hq]
  have hs:sqrt (1-s^2)=C.q^2:=by change sqrt (1-(endpoint (C.q^2))^2)=C.q^2;rw [endpoint,sq_sqrt haux,sub_sub_cancel,sqrt_sq (sq_nonneg C.q)]
  have hz:actualForce C.frame hr hr1 (x,z) (startIndex i)=C.frame.force r x := zero_gain_force hp C.frame hr hr1 x z.1 z.2 i
  unfold qPair
  rw [hz,actual_output_force hp,VisitCoefficientPhysicalCube.native_force]
  change meanForce μ F r x-outForce C.frame r x B-(meanForce μ F r x-axisForce μ F r x s (φ w.1))=_
  have hB:outForce C.frame r x B=axisForce μ F r x s B:=by
    unfold outForce axisForce
    rw [VisitCoefficientPhysicalCube.native_force,hs]
  rw [hB];abel

theorem gain_lip (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) :
    let s:=endpoint (C.q^2)
    let F:=scaledPotential C.U C.a
    let μ:=gibbs F
    ∃hs:0≤s, LipschitzWith (⟨C.a*(r*s),mul_nonneg C.pars.1.le (mul_nonneg hr.le hs)⟩:ℝ≥0) (axisForce μ F r x s) := by
  intro s F μ
  have hq:=C.frame.q_ceil
  have haux:0≤1-(C.q^2)^2:=by nlinarith only [mul_self_le_mul_self (sq_nonneg C.q) hq]
  have ht:0≤s:=sqrt_nonneg _
  have hs:sqrt (1-s^2)=C.q^2:=by change sqrt (1-(endpoint (C.q^2))^2)=C.q^2;rw [endpoint,sq_sqrt haux,sub_sub_cancel,sqrt_sq (sq_nonneg C.q)]
  have hl:=actual_meanForce_lipschitz C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode (r*C.q^2)
    (mul_pos hr (sq_pos_of_pos C.frame.q_pos)) ((mul_le_of_le_one_right hr.le (hq.trans (by norm_num))).trans hr1)
  refine ⟨ht,LipschitzWith.of_dist_le_mul ?_⟩
  intro y z
  change dist (meanForce μ F (r*sqrt (1-s^2)) (x+(r*s) • y)) (meanForce μ F (r*sqrt (1-s^2)) (x+(r*s) • z))≤(C.a*(r*s))*dist y z
  rw [hs]
  exact (hl.dist_le_mul _ _).trans_eq (by simp [dist_eq_norm,←smul_sub,norm_smul,abs_of_pos hr,abs_of_nonneg ht,mul_assoc];exact Or.inl rfl)

theorem pair_price (C:Data d) (hp:1≤C.p) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (i:Clock C.p)
    (φ:E≃E) {k:ℝ≥0} (hφ:LipschitzWith k φ) (Ψ:E×E→E×E)
    (hΨ:MeasurePreserving Ψ ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E))) :
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let u:=node ((2^C.p)^2) i
    let s:=endpoint (C.q^2)
    let B:=fun z:E×E=>fittedC C.frame hr hr1 u (x,z)
    let D:=fun z:E×E=>B z-φ (Ψ z).1
    let H:=fun z:E×E=>qPair C hr hr1 x i φ (Ψ z) z
    MemLp D 2 Γ ∧ MemLp H 2 Γ ∧ VisitGaussianInitialMismatch.rms Γ H≤
      (C.a*(r*s))*VisitGaussianInitialMismatch.rms Γ D := by
  intro Γ u s B D H
  have mW:MemLp (fun z:E×E=>z.1) 2 Γ:=(IsGaussian.memLp_id (stdGaussian E) 2 (by norm_num)).comp_measurePreserving (measurePreserving_fst (μ:=stdGaussian E) (ν:=stdGaussian E))
  have mB:MemLp B 2 Γ:=by
    have hF(j:Cube C.p):MemLp (fun z:E×E=>thetaW C.p r (1/2) (C.q^2) C.L u 1 (1/2) j • actualForce C.frame hr hr1 (x,z) j) 2 Γ:=
      (fit_mem C.frame hr hr1 x j).const_smul (thetaW C.p r (1/2) (C.q^2) C.L u 1 (1/2) j)
    exact mW.add (memLp_finsetSum (Finset.univ:Finset (Cube C.p)) (fun j _=>hF j))
  have mR:MemLp (fun z:E×E=>φ (Ψ z).1) 2 Γ:=
    ((VisitFreshAutomaticRMS.of_lip (stdGaussian E) φ hφ).comp_measurePreserving (measurePreserving_fst (μ:=stdGaussian E) (ν:=stdGaussian E))).comp_measurePreserving hΨ
  have mD:MemLp D 2 Γ:=mB.sub mR
  obtain ⟨hs,hf⟩:=gain_lip C hr hr1 x
  have hEq:H=fun z=>axisForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r x s (φ (Ψ z).1)-
      axisForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r x s (B z):=funext (fun z=>genuine_pair C hp hr hr1 x i φ (Ψ z) z)
  have hpt(z:E×E):‖H z‖≤(C.a*(r*s))*‖D z‖ := by
    rw [hEq]
    exact (hf.norm_sub_le _ _).trans_eq (by rw [norm_sub_rev];rfl)
  have hS:AEStronglyMeasurable H Γ:=by
    rw [hEq]
    exact (hf.continuous.comp_aestronglyMeasurable mR.aestronglyMeasurable).sub (hf.continuous.comp_aestronglyMeasurable mB.aestronglyMeasurable)
  have hH:MemLp H 2 Γ:=mD.of_le_mul hS (Filter.Eventually.of_forall hpt)
  exact ⟨mD,hH,VisitGaussianInitialMismatch.mono_lip Γ ⟨C.a*(r*s),mul_nonneg C.pars.1.le (mul_nonneg hr.le hs)⟩ H D hH mD hpt⟩
end
end ColdStartV13.VisitCoefficientSpareViaPosition
#print axioms ColdStartV13.VisitCoefficientSpareViaPosition.pair_price

