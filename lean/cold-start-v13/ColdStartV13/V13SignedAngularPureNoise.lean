import ColdStartV13.V13SignedAngularCalibratedPrefix
import ColdStartV13.V13SignedAngularNoiseBlock
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainPath ColdStartV13.GainCenterField ColdStartV13.GaussianSobolev
open ColdStartV13.GibbsCurvature ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.SignedAngularOrderedLift
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.SignedAngularCanonicalInverse
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularCalibratedPrefix ColdStartV13.SignedAngularMaterialLaw
open ColdStartV13.SignedAngularScheduleScale ColdStartV13.SignedAngularNoiseBlock
namespace ColdStartV13.SignedAngularPureNoise
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "X" => E×W
local notation "Path" => C(UnitInterval,E)

/-- The angular calibration acts exclusively in the two original
Gaussian variables. The external center enters the posterior but is
not varied when the material correction acts. -/
theorem original_noise_decomp {U:E→ℝ} {κ a r t ψ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (Y Q:ℝ×X→Path)
    (hQc:∀p,t^2+(signedAngle ψ p.1)^2<1→ContDiffAt ℝ 1 Q p)
    (hY:∀z,t^2+(signedAngle ψ z)^2<1→∀q:X,
      Y (z,q)=affine r t (signedAngle ψ z) (packed q.1 q.2.1 q.2.2)+orderedOp r t (signedAngle ψ z) (Q (z,q)))
    (hQ:∀z,t^2+(signedAngle ψ z)^2<1→∀q:X,∀s,
      Q (z,q) s=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ z) s) (Y (z,q) s))
    (s:UnitInterval) (z:ℝ) (hz:t^2+(signedAngle ψ z)^2<1) (x:E) (w:W):
    let F:=scaledPotential U a
    let P:=fun q:Gain×W=>pairForce (gibbs F) F r (r • x) q.1 q.2
    let g:=gainAt t ψ s z
    let h:=tangent ψ s
    let O:=fun θ w=>obs r t (signedAngle ψ θ) w.1 w.2 (Q (θ,(x,w))) s
    let J:=(fderiv ℝ (O z) w).inverse
    let B:=fderiv ℝ (fun p:W=>Q (z,(x,p)) s) w
    let v₀:=physicalDrift r h (Q (z,(x,w)) s)
    let V:=J (deriv (fun θ=>O θ w) z - v₀)
    deriv (fun θ=>Q (θ,(x,w)) s) z=fderiv ℝ P (g,O z w) (h,v₀)+B V :=by
  intro F P g h O J B v₀ V
  let R:=fun q:X=>observe r t (signedAngle ψ z) (fun p:X=>Q (z,p)) s q
  have hQC:ContDiffAt ℝ 1 (fun p:X=>Q (z,p)) (x,w):=
    (hQc (z,(x,w)) hz).comp (x,w) (contDiffAt_const.prodMk contDiffAt_id)
  have hR:DifferentiableAt ℝ R (x,w):=(observe_smooth hQC s).differentiableAt one_ne_zero
  have hb:=ordered_noise_inverse hk ha hr hr1 hU hsc hLip x₀ hmode hz x
    (fun p=>Y (z,(x,p))) (fun p=>Q (z,(x,p))) (fun p=>hY z hz _) (fun p=>hQ z hz _) s
  have hV:=inverse_on_noise R (x,w) (deriv (fun θ=>O θ w) z-v₀) hR (hb.2 w).2
  change (fderiv ℝ (fun q:X=>(q.1,R q)) (x,w)).inverse (0,deriv (fun θ=>O θ w) z-v₀)=(0,V) at hV
  have hB : B=(fderiv ℝ (fun q:X=>Q (z,q) s) (x,w)).comp (ContinuousLinearMap.inr ℝ E W):=by
    let T:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ s
    have hd : DifferentiableAt ℝ (fun q:X=>Q (z,q) s) (x,w):=
      T.differentiableAt.comp (x,w) (hQC.differentiableAt one_ne_zero)
    exact (hd.hasFDerivAt.comp w (hasFDerivAt_prodMk_right x w)).fderiv
  have hc:=
    (angular_chain_on_prefix hk ha hr hr1 hU hsc hLip x₀ hmode Y Q hQc hY hQ s z hz (x,w)).deriv
  change deriv (fun θ=>Q (θ,(x,w)) s) z= fderiv ℝ P (g,O z w) (h,v₀)+
    fderiv ℝ (fun q:X=>Q (z,q) s) (x,w)
      ((fderiv ℝ (fun q:X=>(q.1,R q)) (x,w)).inverse (0,deriv (fun θ=>O θ w) z-v₀)) at hc
  rw [hV] at hc
  rw [hB]
  exact hc
end
end ColdStartV13.SignedAngularPureNoise
#print axioms ColdStartV13.SignedAngularPureNoise.original_noise_decomp

