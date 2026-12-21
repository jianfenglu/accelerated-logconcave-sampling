import ColdStartV13.V13SignedAngularActualMaterial
import ColdStartV13.V13SignedAngularPointwiseDiv
import ColdStartV13.V13SignedAngularReadoutSmooth
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GainPath ColdStartV13.GainCenterField
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularCanonicalInverse ColdStartV13.SignedAngularActualMaterial
open ColdStartV13.SignedAngularPointwiseDiv ColdStartV13.SignedAngularProductDiv
open ColdStartV13.SignedAngularMaterialLaw ColdStartV13.SignedAngularReadoutSmooth
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.CurvatureBridge ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing ColdStartV13.GainFieldLipschitz
open ColdStartV13.ObservationDerivatives ColdStartV13.GainActualForwardClock
namespace ColdStartV13.SignedAngularPointwiseMaterial
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "X" => E×W
local notation "Path" => C(UnitInterval,E)

set_option maxHeartbeats 380000 in
/-- The true material derivative is the noise divergence at every
seed of both original legs, not merely for almost every seed with an
exceptional set that could move during the calibration. -/
theorem strong_material_at_prefix {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hd:t^2+θ^2<1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (Y Q:X→Path) (hQC:ContDiff ℝ 2 Q)
    (hY:∀p,Y p=affine r t θ (packed p.1 p.2.1 p.2.2)+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (s:UnitInterval) (x:E) (h:Gain) (v:E) :
    let F:=scaledPotential U a
    let μ:=gibbs F
    let g:Gain:=(orderedGain t θ false s,orderedGain t θ true s)
    let O:=fun z:W=>observe r t θ Q s (x,z)
    let P:=fun p:Gain×W=>pairForce μ F r (r • x) p.1 p.2
    (fun w=>inner ℝ (fderiv ℝ P (g,O w) (h,physicalDrift r h (P (g,O w)))) v)=
      div (fun w=>(fderiv ℝ O w).inverse (-(centerJacobian μ r g h (r • x,O w) v))) :=by
  intro F μ g O P
  let f:=fun w=>inner ℝ (fderiv ℝ P (g,O w) (h,physicalDrift r h (P (g,O w)))) v
  let K:=fun w=>(fderiv ℝ O w).inverse (-(centerJacobian μ r g h (r • x,O w) v))
  have hOC:ContDiff ℝ 2 O:=contDiff_iff_contDiffAt.mpr fun z=>
    (observe_smooth (hQC.contDiffAt (x:=(x,z))) s).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hb:=ordered_noise_inverse hk ha hr hr1 hU hsc hLip x₀ hmode hd x
    (fun w=>Y (x,w)) (fun w=>Q (x,w)) (fun w=>hY _) (fun w=>hQ _) s
  have hg:g∈disk:=by
    change (orderedGain t θ false s)^2+(orderedGain t θ true s)^2<1
    obtain ⟨h₁,h₂⟩:=orderedGain_sq_le t θ s
    exact (add_le_add h₁ h₂).trans_lt hd
  let A:=fun w:W=>(g,O w)
  have hAC:ContDiff ℝ 1 A:=contDiff_const.prodMk (hOC.of_le (by norm_num))
  have hP(w:W):ContDiffAt ℝ 2 P (A w):=by
    let R:=fun p:Gain×X=>pairForce μ F r p.2.1 p.1 p.2.2
    have hRR:=joint_readout_smooth (c:=1) 2 hk ha hr hU hsc hLip x₀ hmode (g,(r • x,O w)) hg
    have hR:ContDiffAt ℝ (2:ℕ) R (g,(r • x,O w)):=by simpa only [R,μ,F,one_smul] using hRR
    have hA:ContDiff ℝ 2 (fun p:Gain×W=>(p.1,(r • x,p.2))):=contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    exact hR.comp (A w) hA.contDiffAt
  have hMC:Continuous f:=by
    apply continuous_iff_continuousAt.mpr
    intro w
    have hD:=((hP w).fderiv_right (m:=1) (by norm_num)).comp w hAC.contDiffAt
    have hf:=((hP w).of_le (m:=1) (by norm_num)).comp w hAC.contDiffAt
    have hg:ContDiffAt ℝ 1 (fun p=>physicalDrift r h (P (A p))) w:=by
      exact (hf.const_smul (-r)|>.const_smul h.1).prodMk (hf.const_smul (-r)|>.const_smul h.2)
    exact (hD.clm_apply (contDiffAt_const.prodMk hg)).continuousAt.inner continuousAt_const
  let a₀:NNReal:=⟨a,ha.le⟩
  have hF:ContDiff ℝ 1 F := by
    have hh:ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E→L[ℝ]E):=ContinuousLinearMap.contDiff _
    exact hU.comp hh
  have hFL:=lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hZ:=scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hρ:0<r*radius g:=mul_pos hr (Real.sqrt_pos.mpr (sub_pos.mpr hg))
  have hQH:ContDiff ℝ 2 (meanForce μ F (r*radius g)):=contDiff_iff_contDiffAt.mpr fun y=>by
    have hPC:=actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
    have hi:IsOpen (Ioi (0:ℝ) ×ˢ (univ:Set E)):=isOpen_Ioi.prod isOpen_univ
    have hy : (r*radius g,y) ∈ Ioi (0:ℝ) ×ˢ (univ:Set E):=⟨hρ,trivial⟩
    have hh := hPC.contDiffAt (hi.mem_nhds hy)
    exact ContDiffAt.comp (f:=fun y:E=>(r*radius g,y)) y hh (contDiffAt_const.prodMk contDiffAt_id)
  have hCJ:ContDiff ℝ 1 (fun w=>centerJacobian μ r g h (r • x,O w) v):=by
    have hH(w:W):centerJacobian μ r g h (r • x,O w) v=
        velocityLinear r h (fderiv ℝ (meanForce μ F (r*radius g)) (liftedCenter r g (r • x,O w)) v):=by
      have he:=(meanForce_hasFDerivAt hF hFL hZ hρ (liftedCenter r g (r • x,O w))).fderiv
      unfold centerJacobian
      exact congrArg (fun L:E→L[ℝ]E=>velocityLinear r h (L v)) he.symm
    simp_rw [hH]
    have c:ContDiff ℝ 1 (fun w:W=>(r • x,O w)):=
      contDiff_const.prodMk (hOC.of_le (m:=1) (by norm_num))
    have hCenter := ((liftedCenter («E»:=E) r g).contDiff (n:=1)).comp c
    exact (velocityLinear («E»:=E) r h).contDiff.comp (((hQH.fderiv_right (m:=1) (by norm_num)).comp hCenter).clm_apply contDiff_const)
  have hKC:ContDiff ℝ 1 K:=contDiff_iff_contDiffAt.mpr fun w=>by
    have ho:(fderiv ℝ O w).IsInvertible:=
      ⟨(LinearEquiv.ofBijective _ (hb.2 w).2).toContinuousLinearEquiv,rfl⟩
    exact ((ho.contDiffAt_map_inverse.comp w ((hOC.fderiv_right (m:=1) (by norm_num)).contDiffAt)).clm_apply
      (hCJ.contDiffAt.neg))
  exact pointwise_of_compact f K hMC hKC (fun φ hφ hφs=>
    actual_prefix_material hk ha hr hr1 hd hU hsc hLip x₀ hmode Y Q (hQC.of_le (by norm_num)) hY hQ s x h φ hφ hφs v)
end
end ColdStartV13.SignedAngularPointwiseMaterial
#print axioms ColdStartV13.SignedAngularPointwiseMaterial.strong_material_at_prefix

