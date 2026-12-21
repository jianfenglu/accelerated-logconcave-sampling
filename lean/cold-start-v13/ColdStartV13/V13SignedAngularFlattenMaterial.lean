import ColdStartV13.V13SignedAngularPointwiseMaterial
import ColdStartV13.V13SignedAngularHessianSymmetry
import ColdStartV13.V13SignedAngularTangentBank
import ColdStartV13.V13SignedAngularFlatten
import ColdStartV13.V13SignedAngularMaterialSkewIdentity
import ColdStartV13.RegSpaceJointContinuity

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.GainPath ColdStartV13.GainCenterField
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularCanonicalInverse ColdStartV13.SignedAngularHessianDrift
open ColdStartV13.SignedAngularPointwiseMaterial ColdStartV13.SignedAngularTangentBank
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceJointContinuity
open ColdStartV13.GainFieldLipschitz ColdStartV13.ForceMixing
open ColdStartV13.CurvatureBridge ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.SignedAngularFlatten ColdStartV13.SignedAngularPairBochner
open ColdStartV13.SignedAngularProductDiv ColdStartV13.SignedAngularMaterialLaw ColdStartV13.SignedAngularSkewRule
namespace ColdStartV13.SignedAngularFlattenMaterial
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "D" => V (ι⊕ι)
local notation "X" => E×W
local notation "Path" => C(UnitInterval,E)
abbrev flatten (ι:Type) [Fintype ι] : (V ι×V ι)→L[ℝ]V (ι⊕ι) :=
  (split ι).symm.toContinuousLinearMap
abbrev unflatten (ι:Type) [Fintype ι] : V (ι⊕ι)→L[ℝ](V ι×V ι) :=
  (split ι).toContinuousLinearMap

set_option maxHeartbeats 450000 in
/-- Turn the exact material derivative on a true original prefix into
a flat Gaussian divergence, retaining both real noise variables. -/
theorem flat_material {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hd:t^2+θ^2<1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (Y Q:X→Path) (hQC:ContDiff ℝ 2 Q)
    (hY:∀p,Y p=affine r t θ (packed p.1 p.2.1 p.2.2)+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (s:UnitInterval) (x:E) :
    let F:=scaledPotential U a
    let g:Gain:=(orderedGain t θ false s,orderedGain t θ true s)
    let O:=fun p:W=>observe r t θ Q s (x,p)
    let P:=fun p:Gain×W=>pairForce (gibbs F) F r (r • x) p.1 p.2
    let J:=fun (p:D)=>(flatten ι).comp (((fderiv ℝ O (split ι p)).inverse).comp (unflatten ι))
    let H:=fun p:D=>fderiv ℝ (posteriorForce F (r*radius g)) (liftedCenter r g (r • x,O (split ι p)))
    let G:=fun h:Gain=>(flatten ι).comp (gainBank h)
    let M:=fun (h:Gain) (p:D)=>fderiv ℝ P (g,O (split ι p)) (h,physicalDrift r h (P (g,O (split ι p))))
    ContDiff ℝ 2 (fun p:D=>flatten ι (O (split ι p))) ∧ ContDiff ℝ 1 J ∧ ContDiff ℝ 1 H ∧
    (∀p,(J p).comp (fderiv ℝ (fun p:D=>flatten ι (O (split ι p))) p)=ContinuousLinearMap.id ℝ D) ∧
    (∀p,(fderiv ℝ (fun p:D=>flatten ι (O (split ι p))) p).comp (J p)=ContinuousLinearMap.id ℝ D) ∧
    (∀p,(H p).adjoint=H p) ∧
    (∀p:D,P (g,O (split ι p))=Q (x,split ι p) s) ∧
    (∀h p v,inner ℝ (M h p) v=r*noiseDiv Finset.univ (fun i w=>J w (G h (H w v)) i) p) :=by
  intro F g O P J H G M
  have hOC:ContDiff ℝ 2 O:=contDiff_iff_contDiffAt.mpr fun z=>
    (observe_smooth (hQC.contDiffAt (x:=(x,z))) s).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hb:=ordered_noise_inverse hk ha hr hr1 hU hsc hLip x₀ hmode hd x
    (fun w=>Y (x,w)) (fun w=>Q (x,w)) (fun w=>hY _) (fun w=>hQ _) s
  have hInv(p:W):(fderiv ℝ O p).IsInvertible:=
    ⟨(LinearEquiv.ofBijective _ (hb.2 p).2).toContinuousLinearEquiv,rfl⟩
  have hIC:ContDiff ℝ 1 (fun p:W=>(fderiv ℝ O p).inverse):=
    contDiff_iff_contDiffAt.mpr fun p=>(hInv p).contDiffAt_map_inverse.comp p
      (hOC.fderiv_right (m:=1) (by norm_num)).contDiffAt
  have hJC:ContDiff ℝ 1 J:=
    (contDiff_const.clm_comp ((hIC.comp (unflatten ι).contDiff).clm_comp contDiff_const))
  have hDFC:ContDiff ℝ 2 (fun p:D=>flatten ι (O (split ι p))):=
    (flatten ι).contDiff.comp (hOC.comp (unflatten ι).contDiff)
  have hg:g∈disk:=by
    change (orderedGain t θ false s)^2+(orderedGain t θ true s)^2<1
    obtain ⟨h₁,h₂⟩:=orderedGain_sq_le t θ s
    exact (add_le_add h₁ h₂).trans_lt hd
  have hρ:0<r*radius g:=mul_pos hr (Real.sqrt_pos.mpr (sub_pos.mpr hg))
  have hZ:=scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hPH:ContDiff ℝ 2 (posteriorForce F (r*radius g)):=contDiff_iff_contDiffAt.mpr fun y=>by
    have hJ := posteriorForce_joint_contDiffOn F hZ 2
    have hi:IsOpen (ColdStartV13.HeatMomentJoint.positiveVariance E):=isOpen_lt continuous_const continuous_fst
    have h' := hJ.contDiffAt (hi.mem_nhds (show (r*radius g,y)∈ColdStartV13.HeatMomentJoint.positiveVariance E from hρ))
    exact h'.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hC:ContDiff ℝ 1 H:=
    (hPH.fderiv_right (m:=1) (by norm_num)).comp
      ((((liftedCenter («E»:=E) r g).contDiff).comp
        (contDiff_const.prodMk ((hOC.of_le (m:=1) (by norm_num)).comp (unflatten ι).contDiff))))
  have hId(p:D):(J p).comp (fderiv ℝ (fun p:D=>flatten ι (O (split ι p))) p)=ContinuousLinearMap.id ℝ D:=by
    have hO := (hOC.differentiable (by norm_num) (split ι p)).hasFDerivAt.comp p (unflatten ι).hasFDerivAt
    have hd := ((flatten ι).hasFDerivAt.comp p hO).fderiv
    change fderiv ℝ (fun q:D=>flatten ι (O (split ι q))) p = _ at hd
    rw [hd]
    apply ContinuousLinearMap.ext
    intro v
    simp only [J,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
    change (split ι).symm ((fderiv ℝ O (split ι p)).inverse
      (split ι ((split ι).symm ((fderiv ℝ O (split ι p)) (split ι v)))))=v
    rw [(split ι).apply_symm_apply,(hInv (split ι p)).inverse_apply_self,(split ι).symm_apply_apply]
  have hId' (p:D):(fderiv ℝ (fun p:D=>flatten ι (O (split ι p))) p).comp (J p)=ContinuousLinearMap.id ℝ D:=by
    have hO := (hOC.differentiable (by norm_num) (split ι p)).hasFDerivAt.comp p (unflatten ι).hasFDerivAt
    have hd := ((flatten ι).hasFDerivAt.comp p hO).fderiv
    change fderiv ℝ (fun q:D=>flatten ι (O (split ι q))) p = _ at hd
    rw [hd]
    apply ContinuousLinearMap.ext
    intro v
    simp only [J,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
    change (split ι).symm ((fderiv ℝ O (split ι p))
      (split ι ((split ι).symm ((fderiv ℝ O (split ι p)).inverse (split ι v)))))=v
    rw [(split ι).apply_symm_apply,(hInv (split ι p)).self_apply_inverse,(split ι).symm_apply_apply]
  have hConj(h:Gain)(v:E)(p:D):
    (split ι) (J p (G h (H p v)))=(fderiv ℝ O (split ι p)).inverse (gainBank h (H p v)):=by
    dsimp only [J,G,ContinuousLinearMap.comp_apply]
    change (split ι) ((split ι).symm ((fderiv ℝ O (split ι p)).inverse
      ((split ι) ((split ι).symm (gainBank h (H p v))))))=_
    rw [(split ι).apply_symm_apply,(split ι).apply_symm_apply]
  have hF : ContDiff ℝ 1 F := by
    have hs:ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E→L[ℝ]E):=ContinuousLinearMap.contDiff _
    exact hU.comp hs
  have hFL:=lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip (⟨a,ha.le⟩:NNReal)
  have hf(q:X)(u:UnitInterval):Q q u=meanForce (gibbs F) F (width r t θ u) (Y q u):=by
    rw [hQ q u]
    exact (meanForce_eq_gradient_smoothed hF hFL hZ ((width_bounds hr hr1 hd u).1.trans_le
      (width_bounds hr hr1 hd u).2.1) _).symm
  have hPQ(p:D):P (g,O (split ι p))=Q (x,split ι p) s:=by
    exact pairForce_obs r t θ x (split ι p).1 (split ι p).2 F (Y (x,split ι p))
      (Q (x,split ι p)) (hY _) (hf _) s (G:=g) rfl
  refine ⟨hDFC,hJC,hC,hId,hId',fun p=>posterior_hessian_self_adjoint hk ha hρ hU hsc hLip x₀ hmode _,hPQ,?_⟩
  intro h p v
  set K:=fun w:D=>J w (G h (H w v)) with hK
  have hKC:ContDiff ℝ 1 K:=hJC.clm_apply ((G h).contDiff.comp (hC.clm_apply contDiff_const))
  have hdiv:=strong_material_at_prefix hk ha hr hr1 hd hU hsc hLip x₀ hmode Y Q hQC hY hQ s x h v
  have hei(q:W): (fderiv ℝ O q).inverse (-(centerJacobian (gibbs F) r g h (r • x,O q) v))
      =r • split ι (K ((split ι).symm q)):=by
    rw [centerJacobian_actual hk ha hr hU hsc hLip x₀ hmode g h hg (r • x,O q) v]
    rw [hK,hConj,ContinuousLinearEquiv.apply_symm_apply]
    change (fderiv ℝ O q).inverse ((r*h.1) • H ((split ι).symm q) v,(r*h.2) • H ((split ι).symm q) v)=_
    have hpair : ((r*h.1) • H ((split ι).symm q) v,(r*h.2) • H ((split ι).symm q) v)=
        r • gainBank h (H ((split ι).symm q) v):=by
      apply Prod.ext <;> simp [gainBank_apply,smul_smul]
    rw [hpair,map_smul]
  have he := congrFun hdiv (split ι p)
  change inner ℝ (M h p) v =
    div (fun w:W=>(fderiv ℝ O w).inverse (-(centerJacobian (gibbs F) r g h (r • x,O w) v))) (split ι p) at he
  rw [he,funext hei]
  exact flat_scaled_divergence K hKC p r
end
end ColdStartV13.SignedAngularFlattenMaterial
#print axioms ColdStartV13.SignedAngularFlattenMaterial.flat_material

