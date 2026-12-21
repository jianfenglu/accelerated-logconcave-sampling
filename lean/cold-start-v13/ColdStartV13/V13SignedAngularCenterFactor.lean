import ColdStartV13.V13SignedAngularSkewEndpoint
import ColdStartV13.V13SignedAngularFlattenMaterial
open Set Filter Finset MeasureTheory InnerProductSpace
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.GainPath ColdStartV13.GainCenterField
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.SignedAngularFlattenMaterial ColdStartV13.SignedAngularPairBochner
open ColdStartV13.SignedAngularFiberContinuity
namespace ColdStartV13.SignedAngularCenterFactor
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "D" => V (ι⊕ι)
local notation "X" => E×W
local notation "Path" => C(UnitInterval,E)

/-- The leading angular column literally factors through the full
physical readout derivative, including its external-center slot.
The noise correction continues to act only on the original two noises. -/
theorem center_factor {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hd:t^2+θ^2<1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (Y Q:X→Path) (hQC:ContDiff ℝ 2 Q)
    (hY:∀p,Y p=affine r t θ (packed p.1 p.2.1 p.2.2)+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (x:E) (s:UnitInterval) (p:D) (G:E→L[ℝ]D):
    let F:=scaledPotential U a
    let g:Gain:=(orderedGain t θ false s,orderedGain t θ true s)
    let O:=fun w:W=>observe r t θ Q s (x,w)
    let J:=((flatten ι).comp ((fderiv ℝ O (split ι p)).inverse.comp (unflatten ι)))
    let H:=fderiv ℝ (posteriorForce F (r*radius g)) (liftedCenter r g (r • x,O (split ι p)))
    let U₀:=fderiv ℝ (fun q:X=>Q q s) (x,split ι p)
    let J₀:=(fderiv ℝ (lifted r t θ Q s) (x,split ι p)).inverse
    let C:=J₀.comp ((ContinuousLinearMap.inl ℝ E W).comp (G.adjoint.comp J.adjoint))
    let U₁:=fderiv ℝ (fun w:D=>Q (x,split ι w) s) p
    U₀.comp C=r • (H.comp (G.adjoint.comp J.adjoint)) ∧
      U₁=U₀.comp ((ContinuousLinearMap.inr ℝ E W).comp (unflatten ι)) :=by
  intro F g O J H U₀ J₀ C U₁
  have hw:r*radius g=width r t θ s:=by
    unfold radius
    change r*Real.sqrt (1-(g.1^2+g.2^2))=r*Real.sqrt (1-g.1^2-g.2^2)
    rw [sub_add_eq_sub_sub]
  have hc:liftedCenter r g (r • x,O (split ι p))=Y (x,split ι p) s:=by
    have he:=center_of_obs r t θ x (split ι p).1 (split ι p).2 (Y (x,split ι p)) (Q (x,split ι p)) (hY (x,split ι p)) s
    rw [he]
    change liftedCenter r g (r • x,O (split ι p))=r • x+
      r • (g.1 • (O (split ι p)).1+g.2 • (O (split ι p)).2)
    simp only [liftedCenter,ColdStartV13.GainFieldLipschitz.centerLinear,add_apply,
      ContinuousLinearMap.comp_apply,_root_.smul_apply,smul_add,smul_smul]
    rfl
  have hH:H=fderiv ℝ (posteriorForce F (width r t θ s)) (Y (x,split ι p) s):=by
    dsimp only [H]
    rw [hw,hc]
  have hFull:U₀.comp (J₀.comp (ContinuousLinearMap.inl ℝ E W))=r • H:=by
    rw [hH]
    exact (physical_center_column 1 hk ha hr hr1 hU hsc hLip x₀ hmode hd Y Q
      (fun q=>hQC.contDiffAt) hY hQ s (x,split ι p)).2.2
  constructor
  · change U₀.comp (J₀.comp ((ContinuousLinearMap.inl ℝ E W).comp (G.adjoint.comp J.adjoint)))=_
    have he:U₀.comp (J₀.comp ((ContinuousLinearMap.inl ℝ E W).comp (G.adjoint.comp J.adjoint)))=
        (U₀.comp (J₀.comp (ContinuousLinearMap.inl ℝ E W))).comp (G.adjoint.comp J.adjoint):=by
      simp only [ContinuousLinearMap.comp_assoc]
    rw [he,hFull,ContinuousLinearMap.smul_comp]
  · have hEv:ContDiff ℝ 2 (fun q:X=>Q q s):=
      ((ContinuousMap.evalCLM ℝ s):Path→L[ℝ]E).contDiff.comp hQC
    have hf:HasFDerivAt (fun w:D=>(x,split ι w)) ((ContinuousLinearMap.inr ℝ E W).comp (unflatten ι)) p:=
      (hasFDerivAt_prodMk_right x (split ι p)).comp p (unflatten ι).hasFDerivAt
    exact ((hEv.differentiable (by norm_num) (x,split ι p)).hasFDerivAt.comp p hf).fderiv
end
end ColdStartV13.SignedAngularCenterFactor
#print axioms ColdStartV13.SignedAngularCenterFactor.center_factor

