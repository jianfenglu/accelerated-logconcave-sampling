import ColdStartV13.V13SignedAngularMaterialLaw
import ColdStartV13.V13SignedAngularOrderedLift
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainCenterField
open ColdStartV13.GainFieldLipschitz ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularMaterialLaw
namespace ColdStartV13.SignedAngularPathForceTime
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "Path" => C(UnitInterval,E)

/-- The force along a gain path has its actual Eulerian material
derivative on each of the true one-sided legs. -/
theorem literal_path_time {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (hd:t^2+θ^2<1) (x:E) (w:W) (Y Q:Path)
    (hY:Y=affine r t θ (packed x w.1 w.2)+orderedOp r t θ Q)
    (hQ:∀s,Q s=posteriorForce (scaledPotential U a) (width r t θ s) (Y s)) :
    let F:=scaledPotential U a
    let P:=fun p:Gain×W=>pairForce (gibbs F) F r (r • x) p.1 p.2
    let O:=fun s=>obs r t θ w.1 w.2 Q (projIcc (0:ℝ) 1 zero_le_one s)
    let M:=fun g h s=>fderiv ℝ P (g,O s) (h,physicalDrift r h (extend Q s))
    (∀s∈Set.Icc (0:ℝ) (1/2),HasDerivWithinAt (extend Q) (M (gainV θ s) (0,2*θ) s) (Set.Icc 0 (1/2)) s) ∧
    (∀s∈Set.Icc (1/2:ℝ) 1,HasDerivWithinAt (extend Q) (M (gainH t θ s) (2*t,0) s) (Set.Icc (1/2) 1) s) :=by
  intro F P O M
  let μ:=gibbs F
  let a₀:NNReal:=⟨a,ha.le⟩
  let c:=projIcc (0:ℝ) 1 zero_le_one
  have hF:ContDiff ℝ 1 F:=by
    have hh:ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E→L[ℝ]E):=ContinuousLinearMap.contDiff _
    exact hU.comp hh
  have hFL:=lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hZ:=scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hQ'(u:UnitInterval):Q u=meanForce μ F (width r t θ u) (Y u):=by
    rw [hQ u]
    exact (meanForce_eq_gradient_smoothed hF hFL hZ
      ((width_bounds hr hr1 hd u).1.trans_le (width_bounds hr hr1 hd u).2.1) _).symm
  have hgen {l b:ℝ}(G:ℝ→Gain)(hG:ContDiff ℝ 1 G)
      (hg:∀u∈Set.Icc l b,G u∈disk)
      (hm:∀u∈Set.Icc l b,G u=(orderedGain t θ false (c u),orderedGain t θ true (c u)))
      (hO:∀u∈Set.Icc l b,HasDerivWithinAt O (actualVelocity μ F r (r • x) G u (O u)) (Set.Icc l b) u) :
      ∀u∈Set.Icc l b,HasDerivWithinAt (extend Q) (M (G u) (deriv G u) u) (Set.Icc l b) u :=by
    intro u hu
    have he(s:ℝ)(hs:s∈Set.Icc l b):P (G s,O s)=extend Q s:=
      pairForce_obs r t θ x w.1 w.2 F Y Q hY hQ' (c s) (hm s hs)
    have h:=pair_readout_smooth hk ha hr hU hsc hLip x₀ hmode (r • x) (G u,O u) (hg u hu)
    have hD:HasDerivWithinAt (fun s=>(G s,O s)) (deriv G u,physicalDrift r (deriv G u) (extend Q u)) (Set.Icc l b) u:=by
      have ho : actualVelocity μ F r (r • x) G u (O u)=physicalDrift r (deriv G u) (extend Q u) :=by
        change physicalDrift r (deriv G u) (P (G u,O u))=_
        rw [he u hu]
      exact (((hG.differentiable one_ne_zero u).hasDerivAt.hasDerivWithinAt).prodMk
        ((hO u hu).congr_deriv ho))
    have hP':HasFDerivAt P (fderiv ℝ P (G u,O u)) (G u,O u):=
      (h.differentiableAt one_ne_zero).hasFDerivAt
    have hpc := hP'.comp_hasDerivWithinAt u hD
    have hc:HasDerivWithinAt (fun s=>P (G s,O s)) (M (G u) (deriv G u) u) (Set.Icc l b) u:=by
      simpa only [M,Function.comp_def] using hpc
    exact hc.congr (fun s hs=>(he s hs).symm) (he u hu).symm
  constructor
  · intro u hu
    have hm(s:ℝ)(hs:s∈Set.Icc (0:ℝ) (1/2)):
      gainV θ s=(orderedGain t θ false (c s),orderedGain t θ true (c s)):=by
      let q:UnitInterval:=⟨s,⟨hs.1,hs.2.trans (by norm_num)⟩⟩
      rw [show c s=q from projIcc_of_mem zero_le_one q.2]
      exact gainV_eq q hs.2
    have h:=hgen (gainV θ) (gainV_smooth θ) (fun v hv=>gainV_disk (t:=t) hd hv) hm
      (fun v hv=>obs_vertical_ode r t θ x w.1 w.2 F Y Q hY hQ' v hv) u hu
    simpa only [gainV_deriv] using h
  · intro u hu
    have hm(s:ℝ)(hs:s∈Set.Icc (1/2:ℝ) 1):
      gainH t θ s=(orderedGain t θ false (c s),orderedGain t θ true (c s)):=by
      let q:UnitInterval:=⟨s,⟨(by norm_num:(0:ℝ)≤1/2).trans hs.1,hs.2⟩⟩
      rw [show c s=q from projIcc_of_mem zero_le_one q.2]
      exact gainH_eq q hs.1
    have h:=hgen (gainH t θ) (gainH_smooth t θ) (fun v hv=>gainH_disk hd hv) hm
      (fun v hv=>obs_horizontal_ode r t θ x w.1 w.2 F Y Q hY hQ' v hv) u hu
    simpa only [gainH_deriv] using h
end
end ColdStartV13.SignedAngularPathForceTime
#print axioms ColdStartV13.SignedAngularPathForceTime.literal_path_time

