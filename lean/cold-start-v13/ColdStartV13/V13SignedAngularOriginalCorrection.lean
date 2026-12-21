import ColdStartV13.V13SignedAngularActualPathInverse
import ColdStartV13.V13SignedAngularPrefixVelocity
import ColdStartV13.V13SignedAngularPureNoise
import ColdStartV13.V13SignedAngularPathForceTime
import ColdStartV13.V13SignedAngularTangentBank
import ColdStartV13.V13SignedAngularCalibratedIntegral
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.GainPath ColdStartV13.GainCenterField ColdStartV13.GainFieldLipschitz
open ColdStartV13.GibbsCurvature ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.SignedAngularOrderedLift
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularMaterialLaw ColdStartV13.SignedAngularScheduleScale
open ColdStartV13.SignedAngularActualPathInverse ColdStartV13.SignedAngularPrefixVelocity
open ColdStartV13.SignedAngularPureNoise ColdStartV13.SignedAngularPathForceTime
open ColdStartV13.SignedAngularTangentBank ColdStartV13.SignedAngularCalibratedIntegral
open ColdStartV13.SignedAngularCalibration
namespace ColdStartV13.SignedAngularOriginalCorrection
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "X" => E×W
local notation "Path" => C(UnitInterval,E)

set_option maxHeartbeats 700000 in
/-- The actual relative Gaussian seed correction satisfies the
signed-path V equation. The B V term cancels exactly, leaving the
difference of two material derivatives. -/
theorem original_calibrated_ode {U:E→ℝ} {κ a r t ψ:ℝ}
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
    (z:ℝ) (hz:t^2+(signedAngle ψ z)^2<1) (x:E) (w:W):
    let F:=scaledPotential U a
    let c:=projIcc (0:ℝ) 1 zero_le_one
    let q:=fun u=>extend (Q (z,(x,w))) u
    let O:=fun θ w u=>obs r t (signedAngle ψ θ) w.1 w.2 (Q (θ,(x,w))) (c u)
    let J:=fun u=>(fderiv ℝ (fun p=>O z p u) w).inverse
    let A:=fun u=>deriv (fun θ=>O θ w u) z
    let h:=fun u=>tangent ψ (c u)
    let V:=correction r J A (fun u=>gainBank (h u)) q
    let g:=fun u=>gainAt t ψ (c u) z
    let P:=fun p:Gain×W=>pairForce (gibbs F) F r (r • x) p.1 p.2
    let M:=fun d u=>fderiv ℝ P (g u,O z w u) (d,physicalDrift r d (q u))
    (∀u∈Set.Icc (0:ℝ) (1/2),HasDerivWithinAt V
      (r • J u (gainBank (h u) (M (0,2*signedAngle ψ z) u) - gainBank (0,2*signedAngle ψ z) (M (h u) u)))
      (Set.Icc 0 (1/2)) u) ∧
    (∀u∈Set.Icc (1/2:ℝ) 1,HasDerivWithinAt V
      (r • J u (gainBank (h u) (M (2*t,0) u) - gainBank (2*t,0) (M (h u) u)))
      (Set.Icc (1/2) 1) u) :=by
  intro F c q O J A h V g P M
  let Z:=fun θ=>Q (θ,(x,w))
  let B:=fun u=>fderiv ℝ (fun p:W=>extend (Q (z,(x,p))) u) w
  let b:=fun u=>extend (deriv Z z) u
  have hZ:DifferentiableAt ℝ Z z:=
    ((hQc (z,(x,w)) hz).comp z (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have hc:ContDiff ℝ 1 (fun p:W=>Q (z,(x,p))):=
    contDiff_iff_contDiffAt.mpr (fun p=>(hQc (z,(x,p)) hz).comp p
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)))
  have hB(u:ℝ):b u=M (h u) u+B u (V u):=by
    let C:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ (c u)
    have hd:HasDerivAt (fun θ=>Q (θ,(x,w)) (c u)) (b u) z:=
      C.hasFDerivAt.comp_hasDerivAt z hZ.hasDerivAt
    have he:=original_noise_decomp hk ha hr hr1 hU hsc hLip x₀ hmode Y Q hQc hY hQ (c u) z hz x w
    rw [hd.deriv] at he
    have hV: (J u) (A u-physicalDrift r (h u) (q u))=V u:=by
      rw [physical_drift,neg_smul,sub_neg_eq_add]
      rfl
    exact he.trans (congrArg (fun v=>M (h u) u+B u v) hV)
  have hA' :=path_velocity_of_angular r t ψ w.1 w.2 Z z
  have hJ' :=original_inverse_path hk ha hr hr1 hU hsc hLip x₀ hmode hz x
    (fun p=>Y (z,(x,p))) (fun p=>Q (z,(x,p))) hc (fun p=>hY z hz _) (fun p=>hQ z hz _) w
  have hq' :=literal_path_time hk ha hr hr1 hU hsc hLip x₀ hmode hz x w
    (Y (z,(x,w))) (Q (z,(x,w))) (hY z hz _) (hQ z hz _)
  have hjm(u:ℝ)(d:Gain):
      -((J u).comp ((velocityLinear r d).comp ((B u).comp (J u))))=
        r • (((J u).comp ((gainBank d).comp (B u))).comp (J u)) :=by
    rw [velocity_iso]
    simp only [ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_assoc]
    let L:W→L[ℝ]W:=(J u).comp ((gainBank d).comp ((B u).comp (J u)))
    change -((-r) • L)=r • L
    apply ContinuousLinearMap.ext
    intro y
    simp only [neg_apply, _root_.smul_apply]
    module
  constructor
  · intro u hu
    let d:Gain:=(0,2*signedAngle ψ z)
    let e:Gain:=(0,-2*ψ)
    let I:=Set.Icc (0:ℝ) (1/2)
    have hG:gainV (signedAngle ψ z) u=g u:=by
      let v:UnitInterval:=⟨u,⟨hu.1,hu.2.trans (by norm_num)⟩⟩
      have hv:c u=v:=projIcc_of_mem zero_le_one v.2
      change gainV (signedAngle ψ z) u=gainAt t ψ (c u) z
      rw [hv]
      exact gainV_eq v hu.2
    have hVJ := (hJ'.1 u hu).congr_deriv (hjm u d)
    have hVA:HasDerivWithinAt A (-r • (gainBank e (q u) + gainBank d (M (h u) u+B u (V u)))) I u:=by
      have hv:HasDerivWithinAt A (-(r • (0,(2*signedAngle ψ z) • b u + (-2*ψ) • q u))) I u:=
        (hA' u hZ).1 hu
      apply hv.congr_deriv
      rw [←hB u]
      simp only [gainBank_apply,d,e,Prod.mk_add_mk,zero_smul,zero_add,add_comm,neg_smul]
    have hVQ:HasDerivWithinAt q (M d u) I u:=by
      have hv:=hq'.1 u hu
      simpa only [hG] using hv
    exact material_correction J A (fun u=>gainBank (h u)) q (B u) (gainBank d) (gainBank e)
      (M d u) (M (h u) u) hVJ hVA ((tangent_variation ψ u).1 hu) hVQ
  · intro u hu
    let d:Gain:=(2*t,0)
    let e:Gain:=(0,0)
    let I:=Set.Icc (1/2:ℝ) 1
    have hG:gainH t (signedAngle ψ z) u=g u:=by
      let v:UnitInterval:=⟨u,⟨(by norm_num:(0:ℝ)≤1/2).trans hu.1,hu.2⟩⟩
      have hv:c u=v:=projIcc_of_mem zero_le_one v.2
      change gainH t (signedAngle ψ z) u=gainAt t ψ (c u) z
      rw [hv]
      exact gainH_eq v hu.1
    have hVJ := (hJ'.2 u hu).congr_deriv (hjm u d)
    have hVA:HasDerivWithinAt A (-r • (gainBank e (q u) + gainBank d (M (h u) u+B u (V u)))) I u:=by
      have hv:HasDerivWithinAt A (-(r • ((2*t) • b u,0))) I u:=
        (hA' u hZ).2 hu
      apply hv.congr_deriv
      rw [←hB u]
      simp only [gainBank_apply,d,e,Prod.mk_add_mk,zero_smul,zero_add,add_zero,neg_smul]
    have hVQ:HasDerivWithinAt q (M d u) I u:=by
      have hv:=hq'.2 u hu
      simpa only [hG] using hv
    have hH:HasDerivWithinAt (fun u=>gainBank («E»:=E) (h u)) (gainBank e) I u:=by
      have he:e=(0:Gain):=rfl
      rw [he,map_zero]
      exact (tangent_variation («E»:=E) ψ u).2 hu
    exact material_correction J A (fun u=>gainBank (h u)) q (B u) (gainBank d) (gainBank e)
      (M d u) (M (h u) u) hVJ hVA hH hVQ

/-- The relative correction starts at zero on the same original seed. -/
theorem original_correction_zero (r t ψ z:ℝ) (w:W) (Q:ℝ→Path) (J:ℝ→W→L[ℝ]W) :
    let c:=projIcc (0:ℝ) 1 zero_le_one
    let A:=fun u=>deriv (fun θ=>obs r t (signedAngle ψ θ) w.1 w.2 (Q θ) (c u)) z
    let h:=fun u=>gainBank («E»:=E) (tangent ψ (c u))
    correction r J A h (extend (Q z)) 0=0:=by
  intro c A h
  have h₀:c 0=⟨0,by norm_num⟩:=projIcc_of_mem zero_le_one (by norm_num)
  have hA:A 0=0:=by
    have he : (fun θ=>obs r t (signedAngle ψ θ) w.1 w.2 (Q θ) (c 0))=fun _=>w:=by
      funext θ
      rw [h₀,obs_vertical r t (signedAngle ψ θ) w.1 w.2 (Q θ) _ (by norm_num)]
      simp
    change deriv (fun θ=>obs r t (signedAngle ψ θ) w.1 w.2 (Q θ) (c 0)) z=0
    rw [he,deriv_const]
  have hh:h 0 (extend (Q z) 0)=0:=by
    change gainBank (tangent ψ (c 0)) _=_
    rw [h₀,gainBank_apply]
    simp [tangent,vertRamp]
  simp only [correction,hA,hh,smul_zero,add_zero,map_zero]

end
end ColdStartV13.SignedAngularOriginalCorrection
#print axioms ColdStartV13.SignedAngularOriginalCorrection.original_calibrated_ode

#print axioms ColdStartV13.SignedAngularOriginalCorrection.original_correction_zero

