import ColdStartV13.VisitCoefficientNativePortPipeline
import ColdStartV13.VisitCoefficientPhysicalDyadic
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
namespace ColdStartV13.VisitCoefficientNativeValueRows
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
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitCoefficientNativePortEnd
open ColdStartV13.VisitCoefficientLocalNativeLagThreshold ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitCoefficientFreshOrbitUnique ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitCoefficientLocalZeroVelocity ColdStartV13.VisitCoefficientLocalBarePoint
open scoped ContDiff ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)





open ColdStartV13.VisitCoefficientNativePortPipeline ColdStartV13.VisitCoefficients
open ColdStartV13.VisitFreshSignedEndpoint
open ColdStartV13.GainAngleRead

def G (C:Data d) (r:ℝ) (x:E) (Ψ:ℝ→E×E→E×E) (A:ℝ→ℝ→E→E→E) (t c:ℝ) (z:E×E):E:=
  let y:=Ψ t z
  z.2+(∑i,thetaG C.p r (1/2) (C.q^2) C.L t c i • sample C r x Ψ A i z)-A (tilt (C.q^2) C.L c) 0 x y.2

theorem gerr_eq (C:Data d) (r:ℝ) (x:E) (Ψ:ℝ→E×E→E×E) (A:ℝ→ℝ→E→E→E) (j:Cube C.p):
    gerr C r x Ψ A j=G C r x Ψ A (node ((2^C.p)^2) j.1) (node (2^C.p) j.2.2):=rfl

theorem value (C:Data d) {r:ℝ} (x:E) (Ψ:ℝ→E×E→E×E) (A:ℝ→ℝ→E→E→E)
    (φ:E≃E) (hφ:∀w,φ w=A (endpoint (C.q^2)) 0 x w) (hA₀:∀θ y w,A 0 θ y w=w)
    (vec:E×E→E×E) (t:ℝ) (b term:Bool):
    Raw C r x Ψ A t false b term φ vec=
      if b then G C r x Ψ A t (1/2)
      else werr C r x Ψ A t (if term then 1 else 0) (1/2):=by
  funext z
  cases b
  · cases term
    · simp only [Raw,datum,coeff,observe,VisitFreshSignedEndpoint.read,Bool.false_eq_true,ite_false,zeroRowW_eq]
      simp [werr,time_zero,tilt,orderedRead,shiftedCenter,hA₀]
    · simp only [Raw,datum,coeff,observe,VisitFreshSignedEndpoint.read,Bool.false_eq_true,ite_false,ite_true]
      simp [werr,time_one,tilt,orderedRead,shiftedCenter,hA₀,hφ]
  · simp only [Raw,datum,coeff,observe,VisitFreshSignedEndpoint.read,Bool.false_eq_true,ite_false,ite_true,zeroRowG_eq C.p C.q C.L r t]
    simp [G,tilt,hA₀]
end
end ColdStartV13.VisitCoefficientNativeValueRows
#print axioms ColdStartV13.VisitCoefficientNativeValueRows.value

