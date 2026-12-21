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
namespace ColdStartV13.VisitCoefficientArbitraryOrbit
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





open ColdStartV13.GainSkewScalar
open ColdStartV13.VisitCoefficientNativePortPipeline

theorem scalar (C:Data d) (r:ℝ) (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→E×E→E×E)
    (HG:Genuine C r A φ Ψ):
    ODE C r (endpoint (C.q^2)) (fun (p:E×E) t=>A t 0 p.1 p.2) :=by
  let s:=endpoint (C.q^2)
  have hs:0≤s:=sqrt_nonneg _
  have hs1:s<1:=by
    have q:=C.frame.q_pos
    have qq:=C.frame.q_ceil
    have hp:0≤1-(C.q^2)^2:=by nlinarith only [pow_le_one₀ (sq_nonneg C.q) (qq.trans (by norm_num):C.q^2≤1) (n:=2)]
    nlinarith only [show s^2=1-(C.q^2)^2 from Real.sq_sqrt hp,show 0<(C.q^2)^2 from pow_pos (sq_pos_of_pos q) 2,hs]
  intro p
  refine ⟨HG.1 0 p.1 p.2,?_⟩
  intro k hk
  have ht:k∈Ioo (-((s+1)/2)) ((s+1)/2):=⟨by linarith only [hk.1,hs],by linarith only [hk.2,hs1]⟩
  have Hk:=HG.2.1 k ht 0 (by rw [abs_zero];linarith only [hs1]) p.1 p.2
  simpa only [GainSkewScalar.axisForce,zero_pow (by decide:2≠0),sub_zero] using Hk.hasDerivWithinAt (s:=Icc 0 s)

theorem unique (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (A B:ℝ→ℝ→E→E→E) (φ ψ:E→E≃E) (Ψ Φ:E→ℝ→E×E→E×E)
    (hA:Genuine C r A φ Ψ) (hB:Genuine C r B ψ Φ) :
    ∀x,φ x=ψ x ∧ ∀u∈Icc (0:ℝ) 1,Ψ x u=Φ x u:=by
  intro x
  exact physical_unique C hr hr1 x
    (fun y t=>A t 0 y.1 y.2) (fun y t=>B t 0 y.1 y.2) (φ x) (ψ x) (Ψ x) (Φ x)
    (scalar C r A φ Ψ hA) (hA.2.2.1 x) (scalar C r B ψ Φ hB) (hB.2.2.1 x)
    (hA.2.2.2 x).1 (hB.2.2.2 x).1
    (fun t ht z=>((hA.2.2.2 x).2 t ht).2 z) (fun t ht z=>((hB.2.2.2 x).2 t ht).2 z)

theorem given (C:Data d) (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H) (term:Bool):
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let r:=radius C.q i.val (List.ofFn a.2)
    let t:ℝ:=u i a
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    ∀A φ Ψ,Genuine C r A φ Ψ → ∀eW eG ePort T M:ℝ,0≤eW→0≤eG→0≤T→0≤M→
      VisitFreshSignedPolynomial.poly d C.p C.q C.L*sqrt (2*VisitFreshMomentPrices.price d 4)≤M→
      let e:=ePort+(eW+eG)/3
      2*e^2≤(τ C r T)⁻¹^322/4→
      (∀x (j:Cube C.p),let v:=node ((2^C.p)^2) j.1;let b:=node (2^C.p) j.2.1;let c:=node (2^C.p) j.2.2
         MemLp (werr C r x (Ψ x) A v b c) 2 Γ ∧ rms Γ (werr C r x (Ψ x) A v b c)≤eW)→
      (∀x j,MemLp (gerr C r x (Ψ x) A j) 2 Γ ∧ rms Γ (gerr C r x (Ψ x) A j)≤eG)→
      (∀x dot b,let D:=Raw C r x (Ψ x) A t dot b term (φ x) (velocity C x hr.1 hr.2)
         MemLp D 2 Γ ∧ rms Γ D≤ePort)→
      ∀x,(∫⁻ w,∫⁻ g,ENNReal.ofReal (∑k,(gaussianE C u i a term .lag x w g k)^2) ∂stdGaussian E ∂stdGaussian E)≤
            ENNReal.ofReal ((r⁻¹)^2*(τ C r T)⁻¹) ∧
         VisitCoefficientLocalVelocityPrice.fibre C u i a term x≤ENNReal.ofReal (2*(e^2+2*e*M)) := by
  intro hr r t Γ A φ Ψ HG
  obtain ⟨B,ψ,Φ,HF,HL⟩:=lag_bill C u i a term
  have eq:=unique C hr.1 hr.2 A B φ ψ Ψ Φ HG HF
  intro eW eG ePort T M hW hG hT hM hm e he W G H
  let v:=fun x:E=>velocity C x hr.1 hr.2
  have Hres (x:E) (dot b:Bool):let f:=fun z=>VisitCoefficientAllClockRows.native C.frame hr.1 hr.2 x t dot b term z-observe (φ x) (Ψ x) (v x) t dot b term z
      MemLp f 2 Γ ∧ rms Γ f≤e:=by
    obtain ⟨Y,Q,hY,hQ,_⟩:=VisitCoefficientGaussianNodeTransfer.native C hr.1 hr.2 x
    exact VisitCoefficientAllPortFeedback.actual C hr.1 hr.2 x Y Q hY hQ (Ψ x) A HG.1 HG.2.1
      (fun s hs=>((HG.2.2.2 x).2 s hs).1) eW eG hW hG t (u i a).property dot b term
      (observe (φ x) (Ψ x) (v x) t dot b term) ePort (W x) (G x) (H x dot b).1 (H x dot b).2
  intro x

  refine ⟨HL T e hT he ?_ x,?_⟩
  · intro y b
    rw [←(eq y).1,←(eq y).2 t (u i a).property]
    exact Hres y false b
  let S:=fun (p:E×E) q=>A q 0 p.1 p.2
  apply velocity_bill C u i a term x S (φ x) (Ψ x) (HG.2.2.1 x) (scalar C r A φ Ψ HG)
    (HG.2.2.2 x).1 _ e M hM hm (Hres x)
  exact fun q hq z=>((HG.2.2.2 x).2 q hq).2 z

end
end ColdStartV13.VisitCoefficientArbitraryOrbit
#print axioms ColdStartV13.VisitCoefficientArbitraryOrbit.given

