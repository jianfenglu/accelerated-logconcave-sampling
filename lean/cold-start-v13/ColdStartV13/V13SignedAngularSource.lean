import ColdStartV13.V13SignedAngularLocalSolve
import ColdStartV13.V13OrderedGainGeometry
import ColdStartV13.ImplicitRowGainNorm
import ColdStartV13.RegSpaceForceIdentity
import ColdStartV13.GainActualForwardClock

open Set Filter Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel ColdStartV13.ImplicitRowGainNorm
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.ImplicitRowPathOrderTerms
open ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularChart
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.RegSpaceGainAffineBudget
open scoped ContDiff Topology

namespace ColdStartV13.SignedAngularSource
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => GainInput (J:=Bool) (ι:=ι)
local notation "Pth" => C(UnitInterval,V ι)

def orderedOp (r t θ : ℝ) : Pth →L[ℝ] Pth :=
  gainOperator (fun j => -(r^2) • orderedGain t θ j) (slope t θ) (slope_integrable t θ)

def orderedKernel (r t θ : ℝ) :=
  gainKernel (fun j => -(r^2) • orderedGain t θ j) (slope t θ)

omit [DecidableEq ι] in
private theorem orderedOp_at (r t θ : ℝ) (y : Pth) (i : ℝ) :
    orderedOp r t θ y (projIcc (0:ℝ) 1 zero_le_one i) =
      ∫ s,orderedKernel r t θ i s • extend y s ∂pathMeasure :=
  gainOperator_kernel _ _ (slope_integrable t θ) y i

private theorem orderedKernel_poly (r t θ i s : ℝ) :
    orderedKernel r t θ i s = orderedKernel r t 0 i s + θ^2 * orderedKernel r 0 1 i s := by
  let p := projIcc (0:ℝ) 1 zero_le_one i
  by_cases hp : s ∈ Icc (0:ℝ) (p:ℝ)
  · by_cases hV : s ∈ V13OrderedGainGeometry.leg true <;>
      by_cases hH : s ∈ V13OrderedGainGeometry.leg false <;>
      simp [orderedKernel,gainKernel,prefixWeight,p,hp,V13OrderedGainGeometry.slope,hV,hH,
        orderedGain,ContinuousMap.smul_apply,smul_eq_mul] <;> ring
  · simp [orderedKernel,gainKernel,prefixWeight,p,hp]

omit [DecidableEq ι] in
theorem orderedOp_poly (r t θ : ℝ) :
    (orderedOp (ι:=ι) r t θ) = orderedOp r t 0 + θ^2 • orderedOp r 0 1 := by
  apply ContinuousLinearMap.ext
  intro y
  apply ContinuousMap.ext
  intro u
  have hu : projIcc (0:ℝ) 1 zero_le_one (u:ℝ)=u :=
    Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one u.2))
  simp only [_root_.add_apply,_root_.smul_apply,
    ContinuousMap.add_apply,ContinuousMap.smul_apply]
  rw [← hu]
  let I (v w : ℝ) := ∫ s, orderedKernel r v w (u:ℝ) s • extend y s ∂pathMeasure
  have he (v w : ℝ) :
      orderedOp r v w y (projIcc (0:ℝ) 1 zero_le_one (u:ℝ)) = I v w :=
    gainOperator_kernel _ _ (slope_integrable v w) y (u:ℝ)
  rw [he,he,he]
  have hInt (v w : ℝ) :
      Integrable (fun s=>orderedKernel r v w (u:ℝ) s • extend y s) pathMeasure :=
    (gainKernel_integrable _ _ (slope_integrable v w) (u:ℝ)).smul_bdd
      ‖y‖ (extend y).continuous.aestronglyMeasurable (Eventually.of_forall (extend_bound y))
  unfold I
  simp_rw [orderedKernel_poly r t θ (u:ℝ),add_smul,mul_smul]
  have hs : Integrable (fun s => θ^2 • (orderedKernel r 0 1 (u:ℝ) s • extend y s)) pathMeasure :=
    (hInt 0 1).smul (θ^2)
  rw [integral_add (hInt t 0) hs,integral_smul]

def affine (r t θ : ℝ) (x : X) : Pth := gainAffinePath r (orderedGain t θ) x

omit [DecidableEq ι] in
theorem affine_poly (r t θ : ℝ) (x : X) :
    affine r t θ x = affine r t 0 x + θ • (affine r 0 1 x - affine r 0 0 x) := by
  apply ContinuousMap.ext
  intro u
  simp only [affine,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
    gainAffinePath_apply]
  apply PiLp.ext
  intro i
  simp [scalarRead_apply,gainAffineCoefficients,Fintype.sum_option,
    PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,orderedGain,smul_eq_mul]
  ring

omit [DecidableEq ι] in
private theorem actual_norm_le {r t θ : ℝ} (hr : 0<r) (hr1 : r≤1) (hdisk : t^2+θ^2<1) :
    ‖orderedOp (ι:=ι) r t θ‖₊ ≤ 3 := by
  exact_mod_cast (gainOperator_norm_le (E:=V ι) _ _ (slope_integrable t θ)).trans
    ((signed_kernel_mass hr t θ).trans (by
      have hr2 : r^2≤1 := pow_le_one₀ hr.le hr1
      have hs : 0≤t^2+θ^2 := by positivity
      exact (mul_le_mul hr2 hdisk.le hs zero_le_one).trans (by norm_num)))

omit [DecidableEq ι] in
/-- Actual pure angular chart on the source radius, exact ordered
Volterra kernel, and original input blocks. No regularity of the
selected physical center is assumed. -/
theorem actual_signed_angular_chart {F : V ι→ℝ} {a : NNReal} {r t ψ z₀ : ℝ}
    (hr : 0<r) (hr1 : r≤1) (hsmall : (a:ℝ)*3≤1/8)
    (hG : ContDiffOn ℝ 2 (Function.uncurry (posteriorForce F))
      (Ioi (0:ℝ) ×ˢ (univ : Set (V ι))))
    (hForce : ∀ q, 0<q → q≤r → LipschitzWith a (posteriorForce F q))
    (hdisk : t^2+(signedAngle ψ z₀)^2<1) (x : X) :
    ∃ Y : ℝ → Pth, ContDiffAt ℝ 2 Y z₀ ∧
      (∀ u : UnitInterval, ContDiffAt ℝ 2
        (fun z => posteriorForce F (width r t (signedAngle ψ z) u) (Y z u)) z₀) ∧
      ∀ z, t^2+(signedAngle ψ z)^2<1 →
        (∀ i : ℝ, extend (Y z - affine r t (signedAngle ψ z) x) i =
          ∫ s,orderedKernel r t (signedAngle ψ z) i s •
            posteriorForce F (extend (width r t (signedAngle ψ z)) s) (extend (Y z) s) ∂pathMeasure) := by
  let h := orderedGain 1 0 false
  let v := orderedGain 0 1 true
  have hh (u : UnitInterval) : |h u|≤1 := by
    change |1*horizRamp (u:ℝ)|≤1
    rw [one_mul,abs_of_nonneg (ramp_bounds u).2.2.1]
    exact (ramp_bounds u).2.2.2
  have hv (u : UnitInterval) : |v u|≤1 := by
    change |1*vertRamp (u:ℝ)|≤1
    rw [one_mul,abs_of_nonneg (ramp_bounds u).1]
    exact (ramp_bounds u).2.1
  have hw (z : ℝ) (u : UnitInterval) :
      r * Real.sqrt (radicand t (signedAngle ψ z) h v u) = width r t (signedAngle ψ z) u := by
    simp [radicand,width,orderedGain,h,v,ContinuousMap.pow_apply,ContinuousMap.smul_apply,
      ContinuousMap.sub_apply,smul_eq_mul]
  have hs : (3:NNReal)*a<1 := by
    have hh' : (3:ℝ)*(a:ℝ)<1 := by linarith
    exact_mod_cast hh'
  obtain ⟨Y,Q,hY,hQ,he⟩ := signed_center_exists_contDiffAt 2 (by norm_num)
    (Function.uncurry (posteriorForce F)) hG
    hr hdisk h v hh hv (orderedOp r t 0) (orderedOp r 0 1)
    (affine r t 0 x) (affine r 0 1 x - affine r 0 0 x)
    hForce
    (fun z hz => by rw [← orderedOp_poly]; exact actual_norm_le hr hr1 hz) hs
  have hD : ∀ᶠ z in 𝓝 z₀, t^2+(signedAngle ψ z)^2<1 := by
    have hc : Continuous (fun z => t^2+(signedAngle ψ z)^2) := by unfold signedAngle; fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const hdisk
  refine ⟨Y,hY,fun u=>?_,fun z hz i=>?_⟩
  · have hE : ContDiffAt ℝ 2 (ContinuousMap.evalCLM ℝ u : Pth →L[ℝ] V ι) (Q (z₀,Y z₀)) :=
      (ContinuousMap.evalCLM ℝ u : Pth →L[ℝ] V ι).contDiff.contDiffAt
    apply (hE.comp z₀ hQ).congr_of_eventuallyEq
    filter_upwards [hD] with z hz
    exact (((he z hz).1 (Y z) u).trans
      (congrArg (fun w => posteriorForce F w (Y z u)) (hw z u))).symm
  · have hy := ((he z hz).2 (Y z)).2 rfl
    rw [← affine_poly,← orderedOp_poly] at hy
    have hsub : Y z-affine r t (signedAngle ψ z) x =
        orderedOp r t (signedAngle ψ z) (Q (z,Y z)) := sub_eq_iff_eq_add'.2 hy
    rw [hsub]
    change orderedOp r t (signedAngle ψ z) (Q (z,Y z)) (projIcc (0:ℝ) 1 zero_le_one i) = _
    rw [orderedOp_at]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by
      change orderedKernel r t (signedAngle ψ z) i s • Q (z,Y z) (projIcc (0:ℝ) 1 zero_le_one s) = _
      rw [(he z hz).1 (Y z),hw]
      rfl

omit [DecidableEq ι] in
/-- Scheduled chart at the literal numerical grade and signed tilt.
The disk is open, so the result includes the two z-endpoints of the
interpolation cube, not just an interior within-derivative. -/
theorem scheduled_actual_signed_angular_chart {U : V ι→ℝ} {κ : ℝ} {A K N : ℕ}
    (hk : 1≤κ) (hK : 1≤K) (hn : 2≤Precision.n A K) (hA : 5≤A)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ)
    (p : ℕ) (L v z₀ : ℝ) (hL : 2≤L) (hv : v∈Icc (0:ℝ) 1) (hz : z₀∈Icc (0:ℝ) 1)
    (x : X) :
    let a : NNReal := ⟨Precision.a A K,(Precision.a_pos hK).le⟩
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let t := time p R v
    let F := scaledPotential U a
    ∃ Y : ℝ → Pth, ContDiffAt ℝ 2 Y z₀ ∧
      (∀ u : UnitInterval, ContDiffAt ℝ 2
        (fun z => posteriorForce F (width r t (tilt R L z) u) (Y z u)) z₀) ∧
      ∀ z, t^2+(tilt R L z)^2<1 →
        (∀ i : ℝ, extend (Y z - affine r t (tilt R L z) x) i =
          ∫ s,orderedKernel r t (tilt R L z) i s •
            posteriorForce F (extend (width r t (tilt R L z)) s) (extend (Y z) s) ∂pathMeasure) := by
  intro a R t F
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr (by linarith : 0<δ)) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have hDisk : t^2+(tilt R L z₀)^2<1 := (graded_gain_disk p hR hR1 hL hv hz).1
  have ha : 0<a := Precision.a_pos hK
  have ha' : (0:ℝ)<a := ha
  have hU : ContDiff ℝ 1 U := contDiff_one_iff_fderiv.mpr
    ⟨hdU,(LipschitzWith.of_dist_le_mul (K:=1) (fun x y => by
       simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using hLip x y)).continuous⟩
  have hqC : ContDiff ℝ 1 (fun _ : V ι => Real.sqrt (a:ℝ)) := contDiff_const
  have hiC : ContDiff ℝ 1 (@id (V ι)) := contDiff_id
  have hf : ContDiff ℝ 1 F := hU.comp (hqC.smul hiC)
  have hGrad : LipschitzWith a (gradient F) := ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient hdU hLip a
  have hInt : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable ha'
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  have hEq {q : ℝ} (hq : 0<q) (y : V ι) :
      meanForce (gibbs F) F q y = posteriorForce F q y :=
    meanForce_eq_gradient_smoothed hf hGrad hInt hq y
  have hG : ContDiffOn ℝ 2 (Function.uncurry (posteriorForce F))
      (Ioi (0:ℝ) ×ˢ (univ : Set (V ι))) :=
    (actual_meanForce_joint_smooth hk ha' hU hsc hLip x₀ hmode 2).congr
      (fun y hy => (hEq hy.1 y.2).symm)
  have hForce (q : ℝ) (hq : 0<q) (hqr : q≤r) :
      LipschitzWith a (posteriorForce F q) := by
    rw [← funext (hEq hq)]
    exact actual_meanForce_lipschitz hk ha' hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  exact actual_signed_angular_chart (a := a) hr hr1 (manuscript_kernel_small hK hn hA)
    hG hForce (ψ := R^2/L) hDisk x


end
end ColdStartV13.SignedAngularSource

#print axioms ColdStartV13.SignedAngularSource.orderedOp_poly
#print axioms ColdStartV13.SignedAngularSource.affine_poly
#print axioms ColdStartV13.SignedAngularSource.actual_signed_angular_chart

#print axioms ColdStartV13.SignedAngularSource.scheduled_actual_signed_angular_chart

