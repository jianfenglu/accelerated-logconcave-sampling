import ColdStartV13.V13SignedAngularOriginalCalibratedIntegral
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
namespace ColdStartV13.SignedAngularExactPrefix
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "D" => V (ι⊕ι)
local notation "X" => E×W
local notation "Path" => C(UnitInterval,E)

set_option maxHeartbeats 950000 in
/-- The actual order-one angular derivative is a Gaussian divergence
of a center-tangent column plus the two integrated canonical skew
columns. This is before any Sobolev norm or angular-order truncation. -/
theorem prefix_divergence {U:E→ℝ} {κ a r t ψ:ℝ}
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
    let H:=fun p:D=>fderiv ℝ (posteriorForce F (r*radius g)) (liftedCenter r g (r • x,O (split ι p)))
    let h:=(flatten ι).comp (gainBank (tangent ψ s))
    let B:=fun p:D=>fderiv ℝ (fun w:D=>Q (z,(x,split ι w)) s) p
    let K:=fun d u=>pathK F r t θ ψ (fun q=>Q (z,q)) x d (c u)
    deriv (fun ξ=>Q (ξ,(x,split ι p)) s) z =
      r • vectorDiv univ (fun i p=>H p (h.adjoint ((J p).adjoint (basisDir i)))) p +
      r^2 • (vectorDiv univ (fun i p=>∫u in (0:ℝ)..(min b (1/2)),B p (K (0,2*θ) u p (basisDir i))) p +
        vectorDiv univ (fun i p=>∫u in (min b (1/2))..b,B p (K (2*t,0) u p (basisDir i))) p) :=by
  intro F θ c s g O J H h B K
  have hS:ContDiff ℝ 2 (fun q:X=>Q (z,q)):=contDiff_iff_contDiffAt.mpr fun q=>
    (hQc (z,q) hz).comp q (contDiffAt_const.prodMk contDiffAt_id)
  have hS' (v:ℝ×X) (hv:t^2+signedAngle ψ v.1^2<1):ContDiffAt ℝ 1 Q v:=(hQc v hv).of_le (by norm_num)
  let P:=fun p:Gain×W=>pairForce (gibbs F) F r (r • x) p.1 p.2
  let M:=fun p:D=>fderiv ℝ P (g,O (split ι p)) (tangent ψ s,physicalDrift r (tangent ψ s) (P (g,O (split ι p))))
  let q:=fun u=>extend (Q (z,(x,split ι p))) u
  let O₀:=fun ξ w u=>obs r t (signedAngle ψ ξ) w.1 w.2 (Q (ξ,(x,w))) (c u)
  let J₀:=fun u=>(fderiv ℝ (fun w=>O₀ z w u) (split ι p)).inverse
  let A:=fun u=>deriv (fun ξ=>O₀ ξ (split ι p) u) z
  let V:=fun u=>flatten ι (correction r J₀ A (fun u=>gainBank (tangent ψ (c u))) q u)
  let Q₀:=fun w:D=>Q (z,(x,split ι w)) s
  have hPair :ContDiff ℝ 2 (fun w:D=>(x,split ι w)):=
    contDiff_const.prodMk (unflatten ι).contDiff
  have hP:ContDiff ℝ 2 Q₀:=((ContinuousMap.evalCLM ℝ s):Path→L[ℝ]E).contDiff.comp (hS.comp hPair)
  have hM := flat_material hk ha hr hr1 hz hU hsc hLip x₀ hmode
    (fun q=>Y (z,q)) (fun q=>Q (z,q)) hS (fun q=>hY z hz q) (fun q=>hQ z hz q) s x
  dsimp only at hM
  rcases hM with ⟨_,hJ,hH,_,_,hSym,hPQ,hMaterial⟩
  have hm:=material_vec H J h M r p (hH.differentiable one_ne_zero)
    (hJ.differentiable one_ne_zero) hSym (hMaterial (tangent ψ s) p)
  have hB:B p=(fderiv ℝ (fun w:W=>Q (z,(x,w)) s) (split ι p)).comp (unflatten ι):=by
    have Hpw:ContDiff ℝ 2 (fun w:W=>(x,w)):=contDiff_const.prodMk contDiff_id
    have hh:Differentiable ℝ (fun w:W=>Q (z,(x,w)) s):=
      ((ContinuousMap.evalCLM ℝ s):Path→L[ℝ]E).differentiable.comp
        ((hS.comp Hpw).differentiable (by norm_num))
    exact ((hh (split ι p)).hasFDerivAt.comp p (unflatten ι).hasFDerivAt).fderiv
  have hDec : deriv (fun ξ=>Q (ξ,(x,split ι p)) s) z=M p+B p (V b):=by
    have hd:=original_noise_decomp hk ha hr hr1 hU hsc hLip x₀ hmode Y Q hS' hY hQ s z hz x (split ι p)
    have hh:P (g,O (split ι p))=Q (z,(x,split ι p)) s:=hPQ p
    rw [hB]
    dsimp only [M]
    rw [hh]
    change _=_+(fderiv ℝ (fun w:W=>Q (z,(x,w)) s) (split ι p))
      (split ι ((split ι).symm (correction r J₀ A (fun u=>gainBank (tangent ψ (c u))) q b)))
    rw [(split ι).apply_symm_apply]
    have hv:correction r J₀ A (fun u=>gainBank (tangent ψ (c u))) q b=
        J₀ b (A b-physicalDrift r (tangent ψ s) (q b)):=by
      (rw [physical_drift,neg_smul,sub_neg_eq_add]; rfl)
    rw [hv]
    exact hd
  have hV:V b=r^2 • ((∫u in (0:ℝ)..(min b (1/2)),skewD (K (0,2*θ) u) p)+
      (∫u in (min b (1/2))..b,skewD (K (2*t,0) u) p)):=
    integrate_original_correction_at hk ha hr hr1 hU hsc hLip x₀ hmode Y Q hQc hY hQ z hz x p b hb
  have hC(d:Gain):FiberC1 (K d):=
    (path_skew_C1 hk ha hr hr1 hz hU hsc hLip x₀ hmode
      (fun q=>Y (z,q)) (fun q=>Q (z,q)) hS (fun q=>hY z hz q) (fun q=>hQ z hz q) x ψ d).reparam
      c continuous_projIcc
  have hSk(d:Gain)(u:ℝ):(K d u p).adjoint= -K d u p:=by
    have Hs:=flat_material hk ha hr hr1 hz hU hsc hLip x₀ hmode
      (fun q=>Y (z,q)) (fun q=>Q (z,q)) hS (fun q=>hY z hz q) (fun q=>hQ z hz q) (c u) x
    dsimp only at Hs
    exact skewBank_skew _ (Hs.2.2.2.2.2.1 p) _ _
  have hPush(d:Gain)(l b:ℝ):B p (∫u in l..b,skewD (K d u) p)=
      vectorDiv univ (fun i p=>∫u in l..b,B p (K d u p (basisDir i))) p:=
    integral_skew_push Q₀ (K d) p l b hP (hC d) (hSk d)
  (rw [hDec,hV,map_smul,map_add,hPush,hPush,hm]; rfl)
end
end ColdStartV13.SignedAngularExactPrefix
#print axioms ColdStartV13.SignedAngularExactPrefix.prefix_divergence

