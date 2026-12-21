import ColdStartV13.V13SignedAngularMaterialTools
import ColdStartV13.V13SignedAngularHessianDrift
import ColdStartV13.V13SignedAngularActualMaterial
import ColdStartV13.V13SignedAngularReadoutSmooth
import ColdStartV13.V13SignedAngularScheduleScale
import ColdStartV13.V13SignedAngularInverseJets
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainPath ColdStartV13.GainCenterField ColdStartV13.GaussianSobolev
open ColdStartV13.GaussianObservationTwo ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainFieldLipschitz ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularCanonicalInverse ColdStartV13.SignedAngularPhysicalAdjoint
open ColdStartV13.SignedAngularActualMaterial ColdStartV13.SignedAngularMaterialLaw
open ColdStartV13.SignedAngularScheduleScale ColdStartV13.SignedAngularReadoutSmooth
open ColdStartV13.SignedAngularHessianDrift ColdStartV13.SignedAngularMaterialChain ColdStartV13.SignedAngularInverseJets
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularVelocityGaussian
namespace ColdStartV13.SignedAngularCalibratedPrefix
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "X" => E×W
local notation "Path" => C(UnitInterval,E)

set_option maxHeartbeats 380000 in
/-- On the original two-leg prefix, the literal angular derivative
splits into the transported material derivative and the calibrated
relative seed velocity. This removes the dependency on D_z^k Q inside
the all-order right hand side once the calibrated skew is integrated. -/
theorem angular_chain_on_prefix {U:E→ℝ} {κ a r t ψ:ℝ}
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
    (s:UnitInterval) (z:ℝ) (hz:t^2+(signedAngle ψ z)^2<1) (p:X) :
    let F:=scaledPotential U a
    let μ:=gibbs F
    let g:=gainAt t ψ s
    let h:=tangent ψ s
    let P:=fun θ=>lifted r t (signedAngle ψ θ) (fun q:X=>Q (θ,q)) s
    let O:=fun θ=>(P θ p).2
    let S:=fun u:Gain×W=>pairForce μ F r (r • p.1) u.1 u.2
    let Dv:=physicalDrift r h (Q (z,p) s)
    let V:= (fderiv ℝ (P z) p).inverse (0,deriv O z-Dv)
    let B:=fderiv ℝ (fun q:X=>Q (z,q) s) p
    HasDerivAt (fun θ=>Q (θ,p) s)
      (fderiv ℝ S (g z,O z) (h,Dv)+B V) z := by
  intro F μ g h P O S Dv V B
  let a₀:NNReal:=⟨a,ha.le⟩
  let read:=fun p:Gain×X=>pairForce μ F r (r • p.2.1) p.1 p.2.2
  have hF : ContDiff ℝ 1 F := by
    have hs:ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E→L[ℝ]E):=ContinuousLinearMap.contDiff _
    exact hU.comp hs
  have hFL:=lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hZ:=scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hDisk (θ:ℝ)(hθ:t^2+(signedAngle ψ θ)^2<1):g θ∈disk:=by
    change (orderedGain t (signedAngle ψ θ) false s)^2+(orderedGain t (signedAngle ψ θ) true s)^2<1
    obtain ⟨h₁,h₂⟩:=orderedGain_sq_le t (signedAngle ψ θ) s
    exact (add_le_add h₁ h₂).trans_lt hθ
  have hEq (θ:ℝ)(hθ:t^2+(signedAngle ψ θ)^2<1)(q:X):Q (θ,q) s=read (g θ,P θ q):=by
    have hf (u:UnitInterval):Q (θ,q) u=meanForce μ F (width r t (signedAngle ψ θ) u) (Y (θ,q) u):=by
      rw [hQ θ hθ q u]
      exact (meanForce_eq_gradient_smoothed hF hFL hZ
        ((width_bounds hr hr1 hθ u).1.trans_le (width_bounds hr hr1 hθ u).2.1) _).symm
    exact (pairForce_obs r t (signedAngle ψ θ) q.1 q.2.1 q.2.2 F (Y (θ,q)) (Q (θ,q)) (hY θ hθ q) hf s (G:=g θ) rfl).symm
  have hP : ContDiffAt ℝ 1 (fun q:ℝ×X=>P q.1 q.2) (z,p):=augmented_smooth 1 r t ψ s Q (z,p) (hQc (z,p) hz)
  have hAux:ContDiffAt ℝ 1 (fun θ:ℝ=>(θ,p)) z:=contDiffAt_id.prodMk contDiffAt_const
  have hT:ContDiffAt ℝ 1 (fun θ=>P θ p) z:=
    ContDiffAt.comp (f:=fun θ:ℝ=>(θ,p)) (g:=fun q:ℝ×X=>P q.1 q.2) z hP hAux
  have hPO:ContDiffAt ℝ 1 O z:=contDiffAt_snd.comp z hT
  have hPD : ContDiffAt ℝ 1 (P z) p:=hP.comp p (contDiffAt_const.prodMk contDiffAt_id)
  have hM:=ordered_noise_inverse hk ha hr hr1 hU hsc hLip x₀ hmode hz p.1
    (fun w=>Y (z,(p.1,w))) (fun w=>Q (z,(p.1,w))) (fun w=>hY z hz _) (fun w=>hQ z hz _) s
  have hInv:(fderiv ℝ (P z) p).IsInvertible:=
    triangular_invertible (observe r t (signedAngle ψ z) (fun q:X=>Q (z,q)) s) p
      (contDiffAt_snd.comp p hPD |>.differentiableAt one_ne_zero) (hM.2 p.2).2
  have hR := joint_readout_smooth (c:=r) 1 hk ha hr hU hsc hLip x₀ hmode (g z,P z p) (hDisk z hz)
  have hC:HasDerivAt (fun θ=>P θ p) (0,deriv O z) z :=
    (hasDerivAt_const z p.1).prodMk (hPO.differentiableAt one_ne_zero).hasDerivAt
  have hg : HasDerivAt g h z:=signed_tangent t ψ s z
  have hI:IsOpen {θ:ℝ|t^2+(signedAngle ψ θ)^2<1}:=isOpen_lt
    (continuous_const.add (by unfold signedAngle;fun_prop)) continuous_const
  have he : (fun θ=>Q (θ,p) s)=ᶠ[𝓝 z] (fun θ=>read (g θ,P θ p)):=
    (show ∀ᶠ θ:ℝ in 𝓝 z,t^2+(signedAngle ψ θ)^2<1 from hI.mem_nhds hz).mono fun θ hθ=>hEq θ hθ p
  have hctrl:=material_chain read g P (fun θ q=>Q (θ,q) s) z p h (deriv O z) Dv hg hC
    (hR.differentiableAt one_ne_zero) (hPD.differentiableAt one_ne_zero) hInv he
    (Eventually.of_forall (hEq z hz))
  let L:Gain×W→L[ℝ]Gain×X:=(ContinuousLinearMap.fst ℝ Gain W).prod
    ((ContinuousLinearMap.inr ℝ E W).comp (ContinuousLinearMap.snd ℝ Gain W))
  have hL:HasFDerivAt (fun w:Gain×W=>(w.1,(p.1,w.2))) L (g z,O z):=
    (ContinuousLinearMap.fst ℝ Gain W).hasFDerivAt.prodMk
      ((hasFDerivAt_prodMk_right p.1 (O z)).comp (g z,O z) (ContinuousLinearMap.snd ℝ Gain W).hasFDerivAt)
  have hRF : HasFDerivAt read (fderiv ℝ read (g z,P z p)) (g z,P z p):=
    (hR.differentiableAt one_ne_zero).hasFDerivAt
  let i := fun w:Gain×W=>(w.1,(p.1,w.2))
  have hRF' : HasFDerivAt read (fderiv ℝ read (g z,P z p)) (i (g z,O z)):=hRF
  have hS' : HasFDerivAt (read ∘ i) ((fderiv ℝ read (g z,P z p)).comp L) (g z,O z):=
    HasFDerivAt.comp (g z,O z) hRF' hL
  have hS : fderiv ℝ S (g z,O z)= (fderiv ℝ read (g z,P z p)).comp L :=hS'.fderiv
  apply hctrl.congr_deriv
  rw [hS,ContinuousLinearMap.comp_apply]
  rfl

set_option maxHeartbeats 380000 in
/-- Literal signed-angle equation before the calibrated skew integral:
the material term is the Gaussian adjoint of the true Hessian field,
not an arbitrary residual. -/
theorem weak_angular_prefix {U:E→ℝ} {κ a r t ψ:ℝ}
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
    (s:UnitInterval) (z:ℝ) (hz:t^2+(signedAngle ψ z)^2<1) (x v:E)
    (φ:W→ℝ) (hφ:ContDiff ℝ 1 φ) (hφs:HasCompactSupport φ) :
    let F:=scaledPotential U a
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let h:=tangent ψ s
    let P:=fun θ=>lifted r t (signedAngle ψ θ) (fun q:X=>Q (θ,q)) s
    let O:=fun θ (w:W)=>(P θ (x,w)).2
    let V:=fun w:W=> (fderiv ℝ (P z) (x,w)).inverse
      (0,deriv (fun θ=>O θ w) z-physicalDrift r h (Q (z,(x,w)) s))
    let B:=fun w:W=>fderiv ℝ (fun q:X=>Q (z,q) s) (x,w)
    let H:=fun w:W=>fderiv ℝ (posteriorForce F (width r t (signedAngle ψ z) s)) (Y (z,(x,w)) s)
    let M:=fun w:W=>(fderiv ℝ (O z) w).inverse (((r*h.1) • H w v),((r*h.2) • H w v))
    (∫ w,φ w*inner ℝ (deriv (fun θ=>Q (θ,(x,w)) s) z-B w (V w)) v ∂Γ) =
      ∫ w,fderiv ℝ φ w (M w) ∂Γ := by
  intro F Γ h P O V B H M
  let μ:=gibbs F
  let g:=gainAt t ψ s z
  let S:=fun q:Gain×W=>pairForce μ F r (r • x) q.1 q.2
  have hQc₀:ContDiff ℝ 1 (fun p:X=>Q (z,p)):=
    contDiff_iff_contDiffAt.mpr (fun p=>(hQc (z,p) hz).comp p (contDiffAt_const.prodMk contDiffAt_id))
  have hh:=actual_prefix_material hk ha hr hr1 hz hU hsc hLip x₀ hmode
    (fun p=>Y (z,p)) (fun p=>Q (z,p)) hQc₀ (hY z hz) (hQ z hz)
    s x h φ hφ hφs v
  have hg:g∈disk:=by
    change (orderedGain t (signedAngle ψ z) false s)^2+(orderedGain t (signedAngle ψ z) true s)^2<1
    obtain ⟨h₁,h₂⟩:=orderedGain_sq_le t (signedAngle ψ z) s
    exact (add_le_add h₁ h₂).trans_lt hz
  have hwidth : r*radius g=width r t (signedAngle ψ z) s := by
    unfold radius
    change r*Real.sqrt (1-((orderedGain t (signedAngle ψ z) false s)^2+
      (orderedGain t (signedAngle ψ z) true s)^2))=_
    unfold width
    congr 2
    ring
  have hcent(w:W):liftedCenter r g (r • x,O z w)=Y (z,(x,w)) s:=by
    rw [liftedCenter_apply,center_of_obs r t (signedAngle ψ z) x w.1 w.2
      (Y (z,(x,w))) (Q (z,(x,w))) (hY z hz (x,w)) s]
    rfl
  have hH(w:W):-(centerJacobian μ r g h (r • x,O z w) v)=((r*h.1) • H w v,(r*h.2) • H w v):=by
    have he:=centerJacobian_actual hk ha hr hU hsc hLip x₀ hmode g h hg (r • x,O z w) v
    simpa only [F,μ,H,hwidth,hcent] using he
  have hQval(w:W):S (g,O z w)=Q (z,(x,w)) s:=by
    let a₀:NNReal:=⟨a,ha.le⟩
    have hF : ContDiff ℝ 1 F := by
      have hs:ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E→L[ℝ]E):=ContinuousLinearMap.contDiff _
      exact hU.comp hs
    have hFL:=lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
    have hZ:=scaled_integrable ha
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
    have hf(u:UnitInterval):Q (z,(x,w)) u=meanForce μ F (width r t (signedAngle ψ z) u) (Y (z,(x,w)) u):=by
      rw [hQ z hz (x,w) u]
      exact (meanForce_eq_gradient_smoothed hF hFL hZ
        ((width_bounds hr hr1 hz u).1.trans_le (width_bounds hr hr1 hz u).2.1) _).symm
    exact pairForce_obs r t (signedAngle ψ z) x w.1 w.2 F (Y (z,(x,w))) (Q (z,(x,w)))
      (hY z hz (x,w)) hf s (G:=g) rfl
  have he(w:W):deriv (fun θ=>Q (θ,(x,w)) s) z-B w (V w)=
      fderiv ℝ S (g,O z w) (h,physicalDrift r h (S (g,O z w))):=by
    have hb := (angular_chain_on_prefix hk ha hr hr1 hU hsc hLip x₀ hmode Y Q hQc hY hQ s z hz (x,w)).deriv
    change deriv (fun θ=>Q (θ,(x,w)) s) z =
      fderiv ℝ S (g,O z w) (h,physicalDrift r h (Q (z,(x,w)) s))+B w (V w) at hb
    rw [hb,hQval,add_sub_cancel_right]
  change (∫w,φ w*inner ℝ _ v ∂Γ)=_
  simp only [he]
  change (∫w,φ w*inner ℝ (fderiv ℝ S (g,O z w) (h,physicalDrift r h (S (g,O z w)))) v ∂Γ)
     = ∫w,fderiv ℝ φ w ((fderiv ℝ (O z) w).inverse (-(centerJacobian μ r g h (r • x,O z w) v))) ∂Γ at hh
  simpa only [M,hH] using hh

end
end ColdStartV13.SignedAngularCalibratedPrefix
#print axioms ColdStartV13.SignedAngularCalibratedPrefix.angular_chain_on_prefix

#print axioms ColdStartV13.SignedAngularCalibratedPrefix.weak_angular_prefix

