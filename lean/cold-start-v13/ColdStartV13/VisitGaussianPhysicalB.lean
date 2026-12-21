import ColdStartV13.VisitGaussianSignedRows
import ColdStartV13.VisitGaussianForceMatrix
import ColdStartV13.V13SignedAngularOriginalReadoutPrice
import ColdStartV13.V13SignedAngularActualReadoutPrice
import ColdStartV13.V13SignedAngularRadiusCancellation
import ColdStartV13.V13SignedAngularInversePrice
import ColdStartV13.V13GainPhysicalSolution
open Set Filter Finset MeasureTheory
open scoped Topology NNReal ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowGainNorm
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.RegSpacePathForces ColdStartV13.SignedAngularActualReadoutPrice
open ColdStartV13.SignedAngularRadiusCancellation ColdStartV13.RegSpaceGainAffineBudget
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13GainPhysicalRows
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.GainFieldLipschitz ColdStartV13.GainActualForwardClock ColdStartV13.CurvatureBridge
open ColdStartV13.VisitGaussianSignedRows ColdStartV13.VisitGaussianForceMatrix
open ColdStartV13.VisitGaussianPhysicalInverse ColdStartV13.ClockMatrixInverse ColdStartV13.VisitGaussianInverseSlots
open private ColdStartV13.VisitGaussianPhysicalInverse.entries_smooth from ColdStartV13.VisitGaussianPhysicalInverse
namespace ColdStartV13.VisitGaussianPhysicalB
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)


def field (Q:X→Path) (out:Option Bool) (s:ℝ) (p:X):X:=includeBlock out (extend (Q p) s)
def normalizedB (a r:ℝ) (Q:X→Path) (out:Option Bool) (s:ℝ):Mat (Option Bool×ι):=
  entries (fun y=>(a*r)⁻¹ • fderiv ℝ (field Q out s) y)

/-- Exact pointwise B of the signed solved physical tape. The prior is only C¹; smoothness of the ordered solution and of the normalized Jacobian follow here. Every real readout time, including every prefix. -/
theorem physical_B {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1)
    (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u)) (out:Option Bool) (s:ℝ) (L:ℕ):
    Smooth (normalizedB a r Q out s) ∧ ∀ w n,n≤2*L→Split
      (jetMatrix (Real.sqrt (1-t^2-θ^2)) w (normalizedB a r Q out s) n)
      ((128*(2*(L:ℝ)+1))^(n+1)):=by
  have H:=original_analytic hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ
  let e:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one s)
  have F:ContDiff ℝ ∞ (field Q out s):=(includeBlock out).contDiff.comp (e.contDiff.comp (H.2.of_le (by simp)))
  refine ⟨ColdStartV13.VisitGaussianPhysicalInverse.entries_smooth _ ((F.fderiv_right (by simp)).const_smul _),fun w n hn=>?_⟩
  apply force_bank _ _ _ F
  have hs:=(ColdStartV13.SignedAngularOriginalReadoutPrice.actual_signed_normalized_B_tensor hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ out w s L n hn).1
  change allSplits (fun v=>((n+1).factorial:ℝ)*(Real.sqrt (1-t^2-θ^2)^n*(a*r)⁻¹)*ColdStartV13.ImplicitRowStarCML.coeffTensor (ColdStartV13.ImplicitRowTaylor.jet (fun z:X=>includeBlock out (extend (Q z) s)) w (n+1)) v) _
  simpa only [rowTensor,sub_zero,div_eq_mul_inv] using hs
end
end ColdStartV13.VisitGaussianPhysicalB
#print axioms ColdStartV13.VisitGaussianPhysicalB.physical_B
