import ColdStartV13.V13SignedAngularJointSeeds
import ColdStartV13.V13SignedAngularPackedObservation
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalRows
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularMarks
open ColdStartV13.SignedAngularJointSeeds ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.SignedAngularPackedObservation
open ColdStartV13.GainActualForwardClock ColdStartV13.GainFieldLipschitz
open ColdStartV13.CurvatureBridge ColdStartV13.ForceMixing ColdStartV13.GaussianConvolution
open private ColdStartV13.SignedAngularSource.actual_norm_le from ColdStartV13.V13SignedAngularSource
namespace ColdStartV13.SignedAngularAllJointPaths
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "D"=>GainInput (J:=Bool) (ι:=ι)
local notation "Path"=>C(UnitInterval,E)

theorem same_chart {F:E→ℝ} {a:NNReal} {r t θ:ℝ}
    (hr:0<r) (hr1:r≤1) (hsmall:(a:ℝ)*3≤1/8) (hd:t^2+θ^2<1)
    (hLip:∀q,0<q→q≤r→LipschitzWith a (posteriorForce F q))
    (p:D) (Y Q Y' Q':Path)
    (hY:Y=affine r t θ p+orderedOp r t θ Q)
    (hY':Y'=affine r t θ p+orderedOp r t θ Q')
    (hQ:∀u,Q u=posteriorForce F (width r t θ u) (Y u))
    (hQ':∀u,Q' u=posteriorForce F (width r t θ u) (Y' u)):
    Y=Y' ∧ Q=Q':=by
  have hA:‖orderedOp (ι:=ι) r t θ‖≤3:=by exact_mod_cast
    ColdStartV13.SignedAngularSource.actual_norm_le (ι:=ι) hr hr1 hd
  have hD:‖Q-Q'‖≤(a:ℝ)*‖Y-Y'‖:=by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro u
    simp only [ContinuousMap.sub_apply,hQ,hQ']
    let v:=width r t θ u
    have hv:0<v:=(width_bounds hr hr1 hd u).1.trans_le (width_bounds hr hr1 hd u).2.1
    have hvr:v≤r:=by
      change r*Real.sqrt _≤r
      refine mul_le_of_le_one_right hr.le (Real.sqrt_le_one.mpr ?_)
      linarith [sq_nonneg (orderedGain t θ false u),sq_nonneg (orderedGain t θ true u)]
    exact ((hLip v hv hvr).norm_sub_le (Y u) (Y' u)).trans
      (mul_le_mul_of_nonneg_left ((Y-Y').norm_coe_le_norm u) a.coe_nonneg)
  have hYd:Y-Y'=orderedOp r t θ (Q-Q'):=by
    rw [map_sub,hY,hY']
    abel
  have hB:‖Y-Y'‖≤3*((a:ℝ)*‖Y-Y'‖):=by
    rw [hYd] at ⊢
    have h:=mul_le_mul hA hD (norm_nonneg _) (by norm_num : (0:ℝ)≤3)
    rw [hYd] at h
    exact ((orderedOp (ι:=ι) r t θ).le_opNorm _).trans h
  have he:Y=Y':=by
    have hm:=mul_le_mul_of_nonneg_right hsmall (norm_nonneg (Y-Y'))
    have hz:‖Y-Y'‖=0:=by nlinarith [norm_nonneg (Y-Y'),hm]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  refine ⟨he,?_⟩
  apply ContinuousMap.ext
  intro u
  rw [hQ,hQ',he]

/-- One literal signed fixed point admits every finite joint order.
The fixed-point witness is not chosen separately for each derivative. -/
theorem joint_all_finite {F:E→ℝ} {a:NNReal} {r t ψ:ℝ}
    (hr:0<r) (hr1:r≤1) (hsmall:(a:ℝ)*3≤1/8)
    (hG:∀ n:ℕ,ContDiffOn ℝ n (Function.uncurry (posteriorForce F)) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hForce:∀q,0<q→q≤r→LipschitzWith a (posteriorForce F q)):
    ∃ Y Q:ℝ×D→Path, (∀ n:ℕ,∀ p,t^2+(signedAngle ψ p.1)^2<1→
      ContDiffAt ℝ n Y p ∧ ContDiffAt ℝ n Q p) ∧
      ∀ p,t^2+(signedAngle ψ p.1)^2<1→
        Y p=affine r t (signedAngle ψ p.1) p.2+orderedOp r t (signedAngle ψ p.1) (Q p) ∧
        ∀ u,Q p u=posteriorForce F (width r t (signedAngle ψ p.1) u) (Y p u):=by
  obtain ⟨Y,Q,_,he⟩:=actual_joint_paths (t:=t) (ψ:=ψ) 1 (by decide) hr hr1 hsmall (hG 1) hForce
  refine ⟨Y,Q,?_,?_⟩
  · intro n p hp
    obtain ⟨Y',Q',hreg,he'⟩:=actual_joint_paths (t:=t) (ψ:=ψ) (n+1) (by omega) hr hr1 hsmall (hG (n+1)) hForce
    have hC:Continuous (fun q:ℝ×D=>t^2+(signedAngle ψ q.1)^2):=by unfold signedAngle;fun_prop
    have hN : ∀ᶠ q in 𝓝 p,t^2+(signedAngle ψ q.1)^2<1:=hC.continuousAt.eventually_lt continuousAt_const hp
    have hE:=hN.mono fun q hq=>same_chart hr hr1 hsmall hq hForce q.2 (Y q) (Q q) (Y' q) (Q' q)
      ((he q hq).1.trans (by rw [kernel])) ((he' q hq).1.trans (by rw [kernel])) (he q hq).2 (he' q hq).2
    have hle:(n:ℕ∞ω)≤((n+1:ℕ):ℕ∞ω):=by exact_mod_cast Nat.le_succ n
    exact ⟨(((hreg p hp).1).of_le hle).congr_of_eventuallyEq (hE.mono fun _ h=>h.1),
      (((hreg p hp).2).of_le hle).congr_of_eventuallyEq (hE.mono fun _ h=>h.2)⟩
  · intro p hp
    simpa only [kernel] using he p hp
end
end ColdStartV13.SignedAngularAllJointPaths
#print axioms ColdStartV13.SignedAngularAllJointPaths.same_chart
#print axioms ColdStartV13.SignedAngularAllJointPaths.joint_all_finite
