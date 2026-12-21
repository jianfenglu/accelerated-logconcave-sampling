import ColdStartV13.V13SignedAngularPathRegularity
import ColdStartV13.V13SignedAngularSkewEndpoint
open Set Filter Finset MeasureTheory
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.GainPath ColdStartV13.GainCenterField
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.SignedAngularScheduleScale ColdStartV13.SignedAngularTangentBank
open ColdStartV13.SignedAngularCalibration ColdStartV13.SignedAngularCalibratedIntegral
open ColdStartV13.SignedAngularOriginalSkew ColdStartV13.SignedAngularFlattenMaterial
open ColdStartV13.SignedAngularPairBochner ColdStartV13.SignedAngularFiberContinuity
open ColdStartV13.SignedAngularSkewEndpoint ColdStartV13.SignedAngularPathRegularity
open ColdStartV13.SignedAngularIntegralSkew
namespace ColdStartV13.SignedAngularOriginalCalibratedIntegral
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "D" => V (ι⊕ι)
local notation "X" => E×W
local notation "Path" => C(UnitInterval,E)

theorem integrate_original_correction {U:E→ℝ} {κ a r t ψ:ℝ}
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
    (z:ℝ) (hz:t^2+(signedAngle ψ z)^2<1) (x:E) (p:D) :
    let F:=scaledPotential U a
    let θ:=signedAngle ψ z
    let c:=projIcc (0:ℝ) 1 zero_le_one
    let w:=split ι p
    let q:=fun u=>extend (Q (z,(x,w))) u
    let O:=fun ξ w u=>obs r t (signedAngle ψ ξ) w.1 w.2 (Q (ξ,(x,w))) (c u)
    let J:=fun u=>(fderiv ℝ (fun w=>O z w u) w).inverse
    let A:=fun u=>deriv (fun ξ=>O ξ w u) z
    let h:=fun u=>tangent ψ (c u)
    let V:=fun u=>flatten ι (correction r J A (fun u=>gainBank (h u)) q u)
    let K:=fun d u=>pathK F r t θ ψ (fun x=>Q (z,x)) x d (c u)
    V 1=r^2 • ((∫u in (0:ℝ)..(1/2),skewD (K (0,2*θ) u) p)+
      (∫u in (1/2:ℝ)..1,skewD (K (2*t,0) u) p)):=by
  intro F θ c w q O J A h V K
  have hS:ContDiff ℝ 2 (fun q:X=>Q (z,q)):=contDiff_iff_contDiffAt.mpr fun q=>
    (hQc (z,q) hz).comp q (contDiffAt_const.prodMk contDiffAt_id)
  have hC(d:Gain):FiberC1 (K d):=
    (path_skew_C1 hk ha hr hr1 hz hU hsc hLip x₀ hmode
      (fun q=>Y (z,q)) (fun q=>Q (z,q)) hS (fun q=>hY z hz q) (fun q=>hQ z hz q) x ψ d).reparam
      c continuous_projIcc
  have hK(d:Gain)(l b:ℝ):IntervalIntegrable (fun u=>skewD (K d u) p) volume l b:=
    (skew_div_continuous (K d) (hC d) p).intervalIntegrable l b
  obtain ⟨h₀,hd₀,hd₁⟩:=original_skew_ode hk ha hr hr1 hU hsc hLip x₀ hmode Y Q hQc hY hQ z hz x p
  have he:=two_leg_ftc (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) V
    (fun u=>r^2 • skewD (K (0,2*θ) u) p) (fun u=>r^2 • skewD (K (2*t,0) u) p)
    h₀ hd₀ hd₁ ((hK (0,2*θ) 0 (1/2)).smul (r^2)) ((hK (2*t,0) (1/2) 1).smul (r^2))
  simpa only [intervalIntegral.integral_smul,smul_add] using he

theorem integrate_original_correction_at {U:E→ℝ} {κ a r t ψ:ℝ}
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
    let w:=split ι p
    let q:=fun u=>extend (Q (z,(x,w))) u
    let O:=fun ξ w u=>obs r t (signedAngle ψ ξ) w.1 w.2 (Q (ξ,(x,w))) (c u)
    let J:=fun u=>(fderiv ℝ (fun w=>O z w u) w).inverse
    let A:=fun u=>deriv (fun ξ=>O ξ w u) z
    let h:=fun u=>tangent ψ (c u)
    let V:=fun u=>flatten ι (correction r J A (fun u=>gainBank (h u)) q u)
    let K:=fun d u=>pathK F r t θ ψ (fun x=>Q (z,x)) x d (c u)
    V b=r^2 • ((∫u in (0:ℝ)..(min b (1/2)),skewD (K (0,2*θ) u) p)+
      (∫u in (min b (1/2))..b,skewD (K (2*t,0) u) p)):=by
  intro F θ c w q O J A h V K
  have hS:ContDiff ℝ 2 (fun q:X=>Q (z,q)):=contDiff_iff_contDiffAt.mpr fun q=>
    (hQc (z,q) hz).comp q (contDiffAt_const.prodMk contDiffAt_id)
  have hC(d:Gain):FiberC1 (K d):=
    (path_skew_C1 hk ha hr hr1 hz hU hsc hLip x₀ hmode
      (fun q=>Y (z,q)) (fun q=>Q (z,q)) hS (fun q=>hY z hz q) (fun q=>hQ z hz q) x ψ d).reparam
      c continuous_projIcc
  have hK(d:Gain)(l b:ℝ):IntervalIntegrable (fun u=>skewD (K d u) p) volume l b:=
    (skew_div_continuous (K d) (hC d) p).intervalIntegrable l b
  obtain ⟨h₀,hd₀,hd₁⟩:=original_skew_ode hk ha hr hr1 hU hsc hLip x₀ hmode Y Q hQc hY hQ z hz x p
  change V 0=0 at h₀
  by_cases hbm:b≤1/2
  · rw [min_eq_left hbm,intervalIntegral.integral_same,add_zero]
    have hd(u:ℝ)(hu:u∈Set.Icc (0:ℝ) b):HasDerivWithinAt V
        (r^2 • skewD (K (0,2*θ) u) p) (Set.Icc 0 b) u:=
      (hd₀ u ⟨hu.1,hu.2.trans hbm⟩).mono (fun _ hx=>⟨hx.1,hx.2.trans hbm⟩)
    have he:=intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb.1
      (fun u hu=>(hd u hu).continuousWithinAt)
      (fun u hu=>((hd u (Ioo_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem (Ioo_subset_Ico_self hu))).mono Ioi_subset_Ici_self) ((hK (0,2*θ) 0 b).smul (r^2))
    rw [h₀,sub_zero,intervalIntegral.integral_smul] at he
    exact he.symm
  · have hmb:(1/2:ℝ)≤b:=le_of_not_ge hbm
    rw [min_eq_right hmb]
    have hd(u:ℝ)(hu:u∈Set.Icc (1/2:ℝ) b):HasDerivWithinAt V
        (r^2 • skewD (K (2*t,0) u) p) (Set.Icc (1/2) b) u:=
      (hd₁ u ⟨hu.1,hu.2.trans hb.2⟩).mono (fun _ hx=>⟨hx.1,hx.2.trans hb.2⟩)
    have he:=two_leg_ftc (by norm_num : (0:ℝ)≤1/2) hmb V
      (fun u=>r^2 • skewD (K (0,2*θ) u) p) (fun u=>r^2 • skewD (K (2*t,0) u) p)
      h₀ hd₀ hd ((hK (0,2*θ) 0 (1/2)).smul (r^2)) ((hK (2*t,0) (1/2) b).smul (r^2))
    simpa only [intervalIntegral.integral_smul,smul_add] using he
end
end ColdStartV13.SignedAngularOriginalCalibratedIntegral
#print axioms ColdStartV13.SignedAngularOriginalCalibratedIntegral.integrate_original_correction
#print axioms ColdStartV13.SignedAngularOriginalCalibratedIntegral.integrate_original_correction_at

