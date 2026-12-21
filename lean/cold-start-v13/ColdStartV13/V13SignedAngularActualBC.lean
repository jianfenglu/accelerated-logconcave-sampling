import ColdStartV13.V13SignedAngularExactPrefix
import ColdStartV13.V13SignedAngularSingleCoefficient
import ColdStartV13.V13SignedAngularPureNoise
open Set Filter Finset MeasureTheory InnerProductSpace
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.GainPath ColdStartV13.GainCenterField
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.SignedAngularScheduleScale ColdStartV13.SignedAngularTangentBank
open ColdStartV13.SignedAngularMaterialLaw
open ColdStartV13.SignedAngularCalibration ColdStartV13.SignedAngularCalibratedIntegral
open ColdStartV13.SignedAngularOriginalSkew ColdStartV13.SignedAngularFlattenMaterial
open ColdStartV13.SignedAngularPairBochner ColdStartV13.SignedAngularFiberContinuity
open ColdStartV13.SignedAngularSkewEndpoint ColdStartV13.SignedAngularPathRegularity
open ColdStartV13.SignedAngularIntegralSkew ColdStartV13.SignedAngularSkewRule
open ColdStartV13.SignedAngularSkewNorm ColdStartV13.SignedAngularPureNoise
open ColdStartV13.SignedAngularOriginalCalibratedIntegral ColdStartV13.SignedAngularTangentBank
open ColdStartV13.SignedAngularSingleCoefficient ColdStartV13.SignedAngularExactPrefix
open ColdStartV13.SignedAngularCenterFactor
namespace ColdStartV13.SignedAngularActualBC
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "D" => V (ι⊕ι)
local notation "X" => E×W
local notation "Path" => C(UnitInterval,E)

set_option maxHeartbeats 950000 in
/-- Exact Appendix A ∂zQ=δ_Z(BC) on each prefix of the signed
real path: B differentiates with respect to physical center and both
seeds, and C has only the actual Gaussian columns. -/
theorem actual_BC {U:E→ℝ} {κ a r t ψ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (Y Q:ℝ×X→Path)
    (hQc:∀p,t^2+(signedAngle ψ p.1)^2<1→ContDiffAt ℝ 2 Q p)
    (hY:∀z,t^2+(signedAngle ψ z)^2<1→∀q:X,
      Y (z,q)=affine r t (signedAngle ψ z) (packed q.1 q.2.1 q.2.2)+orderedOp r t (signedAngle ψ z) (Q (z,q)))
    (hQ:∀z,t^2+(signedAngle ψ z)^2<1→∀q:X,∀s,
      Q (z,q) s=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ z) s) (Y (z,q) s))
    (z:ℝ) (hz:t^2+(signedAngle ψ z)^2<1) (x:E) (p:D) (b:ℝ) (hb:b∈Set.Icc (0:ℝ) 1) :
    let F:=scaledPotential U a
    let θ:=signedAngle ψ z
    let c:=projIcc (0:ℝ) 1 zero_le_one
    let s:=c b
    let g:=gainAt t ψ s z
    let O:=fun w:W=>observe r t θ (fun q=>Q (z,q)) s (x,w)
    let J:=fun (p:D)=>(flatten ι).comp (((fderiv ℝ O (split ι p)).inverse).comp (unflatten ι))
    let _H:=fun p:D=>fderiv ℝ (posteriorForce F (r*radius g)) (liftedCenter r g (r • x,O (split ι p)))
    let h:=(flatten ι).comp (gainBank (tangent ψ s))
    let _B:=fun p:D=>fderiv ℝ (fun w:D=>Q (z,(x,split ι w)) s) p
    let K:=fun d u=>pathK F r t θ ψ (fun q=>Q (z,q)) x d (c u)
    let B₀:=fun p:D=>fderiv ℝ (fun q:X=>Q (z,q) s) (x,split ι p)
    let J₀:=fun p:D=>(fderiv ℝ (lifted r t θ (fun q=>Q (z,q)) s) (x,split ι p)).inverse
    let Z:= (ContinuousLinearMap.inr ℝ E W).comp (unflatten ι)
    let C₀:=fun p:D=>(J₀ p).comp ((ContinuousLinearMap.inl ℝ E W).comp (h.adjoint.comp (J p).adjoint))
    let C:=fun p:D=>C₀ p+r^2 • Z.comp ((∫u in (0:ℝ)..(min b (1/2)),K (0,2*θ) u p)+
      (∫u in (min b (1/2))..b,K (2*t,0) u p))
    deriv (fun ξ=>Q (ξ,(x,split ι p)) s) z =
      vectorDiv univ (fun i p=>B₀ p (C p (basisDir i))) p :=by
  intro F θ c s g O J H h B K B₀ J₀ Z C₀ C
  have hS:ContDiff ℝ 2 (fun q:X=>Q (z,q)):=contDiff_iff_contDiffAt.mpr fun q=>
    (hQc (z,q) hz).comp q (contDiffAt_const.prodMk contDiffAt_id)
  have hPair :ContDiff ℝ 2 (fun w:D=>(x,split ι w)):=
    contDiff_const.prodMk (unflatten ι).contDiff
  let Q₀:=fun w:D=>Q (z,(x,split ι w)) s
  have hP:ContDiff ℝ 2 Q₀:=((ContinuousMap.evalCLM ℝ s):Path→L[ℝ]E).contDiff.comp (hS.comp hPair)
  have hB:ContDiff ℝ 1 B:=hP.fderiv_right (m:=1) (by norm_num)
  have hM := flat_material hk ha hr hr1 hz hU hsc hLip x₀ hmode
    (fun q=>Y (z,q)) (fun q=>Q (z,q)) hS (fun q=>hY z hz q) (fun q=>hQ z hz q) s x
  dsimp only at hM
  have hJC:ContDiff ℝ 1 J:=hM.2.1
  have hHC:ContDiff ℝ 1 H:=hM.2.2.1
  have hC(d:Gain):FiberC1 (K d):=
    (path_skew_C1 hk ha hr hr1 hz hU hsc hLip x₀ hmode
      (fun q=>Y (z,q)) (fun q=>Q (z,q)) hS (fun q=>hY z hz q) (fun q=>hQ z hz q) x ψ d).reparam
      c continuous_projIcc
  have he(p:D): (B₀ p).comp (C₀ p)=r • ((H p).comp (h.adjoint.comp (J p).adjoint)) ∧ B p=(B₀ p).comp Z:=
    center_factor hk ha hr hr1 hz hU hsc hLip x₀ hmode (fun q=>Y (z,q)) (fun q=>Q (z,q)) hS
      (fun q=>hY z hz q) (fun q=>hQ z hz q) x s p h
  have hd:=prefix_divergence hk ha hr hr1 hU hsc hLip x₀ hmode Y Q hQc hY hQ z hz x p b hb
  have hEnd:=recombine_BC B₀ B Z J C₀ H h (K (0,2*θ)) (K (2*t,0)) (hC _) (hC _) hB
    (hHC.differentiable one_ne_zero) (hJC.differentiable one_ne_zero) r 0 (min b (1/2)) b p
    (fun w=>(he w).1) (fun w=>(he w).2)
  exact hd.trans hEnd.symm
end
end ColdStartV13.SignedAngularActualBC
#print axioms ColdStartV13.SignedAngularActualBC.actual_BC

