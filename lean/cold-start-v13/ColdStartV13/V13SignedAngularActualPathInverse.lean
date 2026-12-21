import ColdStartV13.V13SignedAngularPathInverse
import ColdStartV13.V13SignedAngularCanonicalInverse
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.PosteriorHessianContinuity
open ColdStartV13.GainFieldLipschitz ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry ColdStartV13.CurvatureBridge
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularOrderedLift
open ColdStartV13.SignedAngularCanonicalInverse ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.SignedAngularPathInverse
namespace ColdStartV13.SignedAngularActualPathInverse
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "Path" => C(UnitInterval,E)

set_option maxHeartbeats 330000 in
/-- Both one-sided derivatives of the same canonical Gaussian
noise inverse. The derivative of the physical force readout
is on the original initial seed, not on the restarted leg. -/
theorem original_inverse_path {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (hd:t^2+θ^2<1) (x:E) (Y Q:W→Path) (hQc:ContDiff ℝ 1 Q)
    (hY:∀p,Y p=affine r t θ (packed x p.1 p.2)+orderedOp r t θ (Q p))
    (hQ:∀p s,Q p s=posteriorForce (scaledPotential U a) (width r t θ s) (Y p s)) (w:W) :
    let O:=fun p:W=>fun u:ℝ=>obs r t θ p.1 p.2 (Q p) (projIcc (0:ℝ) 1 zero_le_one u)
    let J:=fun u=>(fderiv ℝ (fun p=>O p u) w).inverse
    let B:=fun u=>fderiv ℝ (fun p=>extend (Q p) u) w
    (∀u∈Set.Icc (0:ℝ) (1/2),HasDerivWithinAt J
      (-((J u).comp ((velocityLinear r (0,2*θ)).comp ((B u).comp (J u)))))
      (Set.Icc 0 (1/2)) u) ∧
    (∀u∈Set.Icc (1/2:ℝ) 1,HasDerivWithinAt J
      (-((J u).comp ((velocityLinear r (2*t,0)).comp ((B u).comp (J u)))))
      (Set.Icc (1/2) 1) u) := by
  intro O J B
  let F:=scaledPotential U a
  let μ:=gibbs F
  let a₀:NNReal:=⟨a,ha.le⟩
  let P:=fun u=>projIcc (0:ℝ) 1 zero_le_one u
  have hF : ContDiff ℝ 1 F := by
    have hs:ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E→L[ℝ]E):=ContinuousLinearMap.contDiff _
    exact hU.comp hs
  have hFL:=lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hZ:=scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hf(p:W)(u:UnitInterval):Q p u=meanForce μ F (width r t θ u) (Y p u):=by
    rw [hQ p u]
    exact (meanForce_eq_gradient_smoothed hF hFL hZ ((width_bounds hr hr1 hd u).1.trans_le
      (width_bounds hr hr1 hd u).2.1) _).symm
  have hOD(u:ℝ): DifferentiableAt ℝ (fun p=>O p u) w :=
    (ordered_noise_inverse hk ha hr hr1 hU hsc hLip x₀ hmode hd x Y Q hY hQ (P u)).2 w |>.1
  have hInv(u:ℝ):(fderiv ℝ (fun p=>O p u) w).IsInvertible:=
    ⟨(LinearEquiv.ofBijective _ ((ordered_noise_inverse hk ha hr hr1 hU hsc hLip x₀ hmode hd x Y Q hY hQ
      (P u)).2 w).2).toContinuousLinearEquiv,rfl⟩
  have hgen {l b:ℝ}(hlb:l<b) (G:ℝ→Gain)(hG:ContDiff ℝ 1 G)
      (hg:∀u∈Set.Icc l b,G u∈disk)
      (hm:∀u∈Set.Icc l b,G u=(orderedGain t θ false (P u),orderedGain t θ true (P u)))
      (hODE:∀p u,u∈Set.Icc l b→HasDerivWithinAt (O p)
        (actualVelocity μ F r (r • x) G u (O p u)) (Set.Icc l b) u) :
      ∀u∈Set.Icc l b,HasDerivWithinAt J
        (- (J u).comp ((velocityLinear r (deriv G u)).comp ((B u).comp (J u)))) (Set.Icc l b) u:=by
    intro u hu
    have hJ:=original_leg_inverse_variation hk ha hr hr1 hU hsc hLip x₀ hmode (r • x) G hG hlb hg O
      hODE w (hOD l) (fun u _=>hInv u) u hu
    let D:=fderiv ℝ (fun p=>O p u) w
    let A:=fieldJacobian μ (r • x) r (G u) (deriv G u) (O w u)
    let L:=velocityLinear («E»:=E) r (deriv G u)
    have Hv:= (gainField_hasFDerivAt_space hF hFL hZ (r • x) hr G u (hg u hu) (O w u)).comp w (hOD u).hasFDerivAt
    have hEq : actualVelocity μ F r (r • x) G u ∘ (fun p=>O p u)=fun p=>L (extend (Q p) u):=by
      funext p
      have hq:=pairForce_obs r t θ x p.1 p.2 F (Y p) (Q p) (hY p) (hf p) (P u) (hm u hu)
      have hv:pairForce μ F r (r • x) (G u) (O p u)=Q p (P u):=hq
      change actualVelocity μ F r (r • x) G u (O p u)=L (Q p (P u))
      simp [actualVelocity,L,velocityLinear,hv,smul_smul,mul_comm]
    have hBσ:DifferentiableAt ℝ (fun p=>extend (Q p) u) w:=
      ((ContinuousMap.evalCLM ℝ (P u) : Path→L[ℝ]E).differentiableAt).comp w ((hQc.differentiable one_ne_zero) w)
    have hE: A.comp D=L.comp (B u):=by
      change HasFDerivAt (actualVelocity μ F r (r • x) G u ∘ (fun p=>O p u)) (A.comp D) w at Hv
      rw [hEq] at Hv
      exact Hv.unique (L.hasFDerivAt.comp w hBσ.hasFDerivAt)
    have hDJ:D.comp (J u)=ContinuousLinearMap.id ℝ W:=(hInv u).self_comp_inverse
    have hA:A=(L.comp (B u)).comp (J u):=by
      rw [←hE,ContinuousLinearMap.comp_assoc,hDJ,ContinuousLinearMap.comp_id]
    change HasDerivWithinAt J (-((J u).comp A)) (Set.Icc l b) u at hJ
    simpa only [hA,ContinuousLinearMap.comp_assoc,L] using hJ
  constructor
  · intro u hu
    have hm (s:ℝ)(hs:s∈Set.Icc (0:ℝ) (1/2)):gainV θ s=(orderedGain t θ false (P s),orderedGain t θ true (P s)):=by
      let q:UnitInterval:=⟨s,⟨hs.1,hs.2.trans (by norm_num)⟩⟩
      rw [show P s=q from projIcc_of_mem zero_le_one q.2]
      exact gainV_eq q hs.2
    have he:=hgen (by norm_num : (0:ℝ)<1/2) (gainV θ) (gainV_smooth θ)
      (fun v hv=>gainV_disk (t:=t) hd hv) hm
      (fun p v hv=>obs_vertical_ode r t θ x p.1 p.2 F (Y p) (Q p) (hY p) (hf p) v hv) u hu
    simpa only [gainV_deriv] using he
  · intro u hu
    have hm (s:ℝ)(hs:s∈Set.Icc (1/2:ℝ) 1):gainH t θ s=(orderedGain t θ false (P s),orderedGain t θ true (P s)):=by
      let q:UnitInterval:=⟨s,⟨(by norm_num:(0:ℝ)≤1/2).trans hs.1,hs.2⟩⟩
      rw [show P s=q from projIcc_of_mem zero_le_one q.2]
      exact gainH_eq q hs.1
    have he:=hgen (by norm_num : (1/2:ℝ)<1) (gainH t θ) (gainH_smooth t θ)
      (fun v hv=>gainH_disk hd hv) hm
      (fun p v hv=>obs_horizontal_ode r t θ x p.1 p.2 F (Y p) (Q p) (hY p) (hf p) v hv) u hu
    simpa only [gainH_deriv] using he
end
end ColdStartV13.SignedAngularActualPathInverse
#print axioms ColdStartV13.SignedAngularActualPathInverse.original_inverse_path

