import ColdStartV13.V13GainCOrderedPhysical
import ColdStartV13.V13ScheduledForceReadout
import ColdStartV13.GainHeatHessianOperator
import ColdStartV13.RegSpaceJointContinuity
import ColdStartV13.RegSpaceOperatorNorm

/-!
# Angular C₀ from the same actual scheduled force witness

The H field is the physical posterior Hessian at the genuine
positive-width center. B is the derivative of the same readout
with respect to the r-normalized center and both Gaussian inputs.
The proof uses the actual scheduled readout bound, not a separate
norm premiss for B, H, J or C.
-/
namespace ColdStartV13.V13ScheduledAngularC

open Finset Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.ObservationDerivatives ColdStartV13.GainHeatHessianOperator
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13ScheduledGainRows
open ColdStartV13.V13ScheduledForceReadout
open ColdStartV13.VisitShift ColdStartV13.VisitGrid ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.RegSpaceJointContinuity ColdStartV13.RegSpaceOperatorNorm
open ColdStartV13.V13GainPhysicalC ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open scoped ContDiff Topology

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The C slope uses exactly the same signs and intervals as
the scheduled readout witness. -/
theorem orderedDg_eq_scheduled (t θ s : ℝ) :
    orderedDg (ι:=ι) t θ s =
      ∑ j : Bool,slope t θ j s • includeBlock (ι:=ι) (some j) := rfl

omit [DecidableEq ι] in
/-- The exact center Hessian's operator bound, deduced by testing
the genuine posterior adjoint-energy identity on any vector. -/
theorem posterior_hessian_norm_le {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hs : 0<s) (hs₁ : s≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (y : V ι) :
    ‖fderiv ℝ (posteriorForce (scaledPotential U a) s) y‖≤(a:ℝ) := by
  let F := scaledPotential U a
  let D := fderiv ℝ (meanForce (gibbs F) F s) y
  let ha' : (0:ℝ)<a := ha
  have hd := hU.differentiable one_ne_zero
  have hMap : ContDiff ℝ 1 (fun v : V ι=>Real.sqrt (a:ℝ) • v) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hMap
  have hL := ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient hd hLip a
  have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable ha' (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
      hsc hU.continuous x₀ hmode)
  have he : meanForce (gibbs F) F s=posteriorForce F s :=
    funext (meanForce_eq_gradient_smoothed hF hL hZ hs)
  have hH := (ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature
    hk ha' hs hs₁ hsc hd hLip x₀ hmode).2.1
  have hD : ‖D.adjoint‖≤(a:ℝ) := by
    apply opNorm_le_bound _ a.coe_nonneg
    intro v
    have hv := v13_force_hessian_adjoint_energy hk ha' hs hs₁ hU hsc hLip x₀ hmode y v
    have hu := (hH y v).2
    have hh : ‖D.adjoint v‖^2≤((a:ℝ)*‖v‖)^2 :=
      hv.trans ((mul_le_mul_of_nonneg_left hu a.coe_nonneg).trans_eq (by ring))
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hh
  rw [show fderiv ℝ (posteriorForce (scaledPotential U a) s) y=D from by rw [← he]]
  simpa only [LinearIsometryEquiv.norm_map] using hD

/-- A finite-dimensional path of evaluated Fréchet maps is
continuous in operator norm, even though the unrestricted map
s↦eval_s need not be operator-norm continuous on C([0,1]). -/
theorem derivative_path_eval_continuous (B : Joint (ι:=ι)→L[ℝ] C(UnitInterval,V ι)) :
    Continuous (fun s : ℝ=> (ContinuousMap.evalCLM ℝ
      (projIcc (0:ℝ) 1 zero_le_one s) (M:=V ι)).comp B) := by
  let X := Option Bool × ι
  let θ (j : X) := PiLp.proj (𝕜:=ℝ) 2 (fun _ : X=>ℝ) j
  let T := fun (j : X) s=> (θ j).smulRight (extend (B (basisDir j)) s)
  have hT (j : X) : Continuous (T j) :=
    ((ContinuousLinearMap.smulRightL ℝ (Joint (ι:=ι)) (V ι)) (θ j)).continuous.comp
      (extend (B (basisDir j))).continuous
  have hE : (fun s : ℝ=> (ContinuousMap.evalCLM ℝ
      (projIcc (0:ℝ) 1 zero_le_one s) (M:=V ι)).comp B) = (fun s=>∑ j,T j s) := by
    funext s
    ext1 v
    let P := ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one s) (M:=V ι)
    have he := congrArg (P.comp B) (ColdStartV13.ImplicitRowStarCML.basisDir_sum v)
    have hp (f : C(UnitInterval,V ι)) : P f = extend f s := rfl
    change extend (B v) s = (∑ j,T j s) v
    simpa only [ContinuousLinearMap.comp_apply,map_sum,map_smul,_root_.sum_apply,
      smulRight_apply,T,θ,PiLp.proj_apply,hp] using he.symm
  rw [hE]
  exact continuous_finsetSum _ (fun j _=>hT j)

/-- The actual first posterior jet controls the genuine rectangular
force derivative, with no factor for its two padded Gaussian blocks. -/
theorem padded_posterior_first_norm {Q : Joint (ι:=ι)→V ι} (hQ : Differentiable ℝ Q)
    (out : Option Bool) (x : Joint (ι:=ι)) {a r h : ℝ}
    (ha : 0≤a) (hr : 0<r) (hh₀ : 0<h)
    (hS : allSplits (coeffTensor (jet (includeBlock out ∘ Q) x 1))
      (a*(32*r)^1*h/h^1)) :
    ‖fderiv ℝ Q x‖≤32*a*r := by
  have hc : a*(32*r)^1*h/h^1=32*a*r := by rw [pow_one,pow_one,mul_div_cancel_right₀ _ hh₀.ne']; ring
  rw [hc] at hS
  have hh := multilinear_norm_le_split (by decide : (0:ℕ)<1) _ (by positivity) hS
  have hC : fderiv ℝ (includeBlock out ∘ Q) x = (includeBlock out).comp (fderiv ℝ Q x) :=
    ((includeBlock out).hasFDerivAt.comp x (hQ x).hasFDerivAt).fderiv
  rw [jet,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,norm_iteratedFDeriv_one,hC] at hh
  apply opNorm_le_bound _ (by positivity)
  intro v
  rw [← includeBlock_norm out,← ContinuousLinearMap.comp_apply]
  exact ((includeBlock out).comp (fderiv ℝ Q x)).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))


/-- The actual Gaussian columns are the two noise blocks, with a
literal zero entry in each center coordinate. -/
def gaussianAsJoint (u : Noise (ι:=ι)) : Joint (ι:=ι) :=
  WithLp.toLp 2 (fun q=>q.1.elim 0 (fun j=>u (j,q.2)))

omit [DecidableEq ι] in
theorem gaussianAsJoint_norm (u : Noise (ι:=ι)) : ‖gaussianAsJoint u‖=‖u‖ := by
  rw [← sqrt_energy_eq_norm,← sqrt_energy_eq_norm]
  congr 1
  unfold energy
  rw [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_prod_type]
  simp [gaussianAsJoint]

def gaussianInclusion : Noise (ι:=ι)→L[ℝ]Joint (ι:=ι) :=
  LinearMap.mkContinuous
    { toFun := gaussianAsJoint
      map_add' := by
        intro u v
        apply PiLp.ext
        rintro ⟨j,k⟩
        cases j <;> simp [gaussianAsJoint]
      map_smul' := by
        intro c u
        apply PiLp.ext
        rintro ⟨j,k⟩
        cases j <;> simp [gaussianAsJoint] }
    1 (fun u=>by rw [one_mul]; exact (gaussianAsJoint_norm u).le)

omit [DecidableEq ι] in
theorem gaussianInclusion_norm_le : ‖gaussianInclusion (ι:=ι)‖≤1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  change ‖gaussianAsJoint u‖≤1*‖u‖
  rw [gaussianAsJoint_norm,one_mul]
set_option maxHeartbeats 2600000 in
/-- The first angular C split belongs to the very same witness Y and
its force readout as the original signed gain-center equation. -/
theorem scheduled_angular_C_zero
    {U : V ι→ℝ} {κ : ℝ} {A K N : ℕ}
    (hk : 1≤κ) (hK : 1≤K) (hn : 2≤Precision.n A K) (hA : 5≤A)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ)
    (p : ℕ) (L v z : ℝ) (hL : 2≤L) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let a : NNReal := ⟨Precision.a A K,(Precision.a_pos hK).le⟩
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let t := time p R v
    let θ := tilt R L z
    let ρ := radial t θ
    let dg := orderedDg (ι:=ι) t θ
    let g := orderedGain t θ
    let d : Joint (ι:=ι)→L[ℝ] C(UnitInterval,V ι) := gainAffinePath r g
    let w := fun j=>-(r^2) • g j
    let F := scaledPotential U a
    ∃ Y : Joint (ι:=ι)→C(UnitInterval,V ι), ContDiff ℝ ω Y ∧
      (∀ y i, extend (Y y-d y) i = ∫ s,gainKernel w (slope t θ) i s •
        posteriorForce F (extend (width r t θ) s) (extend (Y y) s) ∂pathMeasure) ∧
      ∀ x,
        let Q := fun s y=>posteriorForce F (extend (width r t θ) s) (extend (Y y) s)
        let B := fun s=>fderiv ℝ (Q s) x
        let H := fun s=>fderiv ℝ (posteriorForce F (extend (width r t θ) s)) (extend (Y x) s)
        let C := coefficient observationMeasure r (includeBlock (none : Option Bool))
          (angularTangent R L) dg B H
        splitBound (fun i k=>(((ρ^2)⁻¹) • C) (gaussianInclusion (basisDir k)) i) (10/L) := by
  intro a R t θ ρ dg g d w F
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr (by linarith : 0<δ)) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have hgeom : Geometry R L t θ := by
    obtain ⟨h0,h1⟩ := time_bounds p R hv.1 hv.2
    exact ⟨hR,hR1,hL,h0,h1,tilt_abs (by linarith) hz.1 hz.2⟩
  have hDisk : t^2+θ^2<1 := (graded_gain_disk p hR hR1 hL hv hz).1
  have hρ : 0<ρ := Real.sqrt_pos.mpr (by linarith : 0<1-t^2-θ^2)
  have hw (s : ℝ) : r*ρ≤extend (width r t θ) s ∧ extend (width r t θ) s≤1 :=
    (width_bounds hr hr1 hDisk _).2
  have ha : 0<a := Precision.a_pos hK
  obtain ⟨Y,hY,hEq,hRead⟩ := scheduled_actual_force_readout hk hK hn hA hsc hdU hLip
    x₀ hmode row p L v z hL hv hz
  refine ⟨Y,hY,hEq,fun x=>?_⟩
  intro Q B H C
  let e (s : ℝ) := ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one s) (M:=V ι)
  have hPos (s : ℝ) : 0<extend (width r t θ) s := (mul_pos hr hρ).trans_le (hw s).1
  have hLu : LipschitzWith 1 (fderiv ℝ U) := LipschitzWith.of_dist_le_mul
    (fun x y=>by simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using hLip x y)
  have hUc : ContDiff ℝ 1 U := contDiff_one_iff_fderiv.mpr ⟨hdU,hLu.continuous⟩
  have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hdU a hLip
  have hMap : ContDiff ℝ 1 (fun v : V ι=>Real.sqrt (a:ℝ) • v) := by fun_prop
  have hFc : ContDiff ℝ 1 F := hUc.comp hMap
  have hZ : Integrable (fun y=>Real.exp (-F y)) volume :=
    scaled_integrable (show (0:ℝ)<a from ha)
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  have hFd (s : ℝ) := posteriorForce_contDiff F ha hFc hLF hZ (hPos s)
  have hQ (s : ℝ) : Differentiable ℝ (Q s) :=
    ((hFd s).differentiable (by simp)).comp ((e s).differentiable.comp (hY.differentiable (by simp)))
  have hB (s : ℝ) : ‖B s‖≤32*(a:ℝ)*r := by
    apply padded_posterior_first_norm (hQ s) (none : Option Bool) x a.coe_nonneg hr (mul_pos hr hρ)
    simpa only [rowTensor,sub_zero,Function.comp_def,Q,F,a,t,θ,R,ρ] using
      (hRead none x 1 (by decide)).2 s |>.1
  have hHn (s : ℝ) : ‖H s‖≤(a:ℝ) :=
    posterior_hessian_norm_le hk ha (hPos s) (hw s).2 hUc hsc hLip x₀ hmode (extend (Y x) s)
  let f := fun s : ℝ=>(extend (width r t θ) s,extend (Y x) s)
  have hfc : Continuous f := (extend (width r t θ)).continuous.prodMk (extend (Y x)).continuous
  have hfc' : Continuous (fun s : ℝ=>jet (posteriorForce F (f s).1) (f s).2 1) :=
    (posteriorForce_jet_joint_continuousOn F hZ 1).comp_continuous hfc (fun s=>hPos s)
  let P := continuousMultilinearCurryFin1 ℝ (V ι) (V ι)
  have hHH : Continuous H := by
    have he : (fun s=>P (jet (posteriorForce F (f s).1) (f s).2 1))=H := by
      funext s
      ext1 q
      simp [P,jet,iteratedFDeriv_one_apply,H,f]
    rw [← he]
    exact P.continuous.comp hfc'
  have hD (s : ℝ) : B s=(H s).comp ((e s).comp (fderiv ℝ Y x)) := by
    unfold B Q H
    change fderiv ℝ (posteriorForce F (extend (width r t θ) s) ∘ (e s) ∘ Y) x=_
    have hy := ((e s).hasFDerivAt.comp x ((hY.differentiable (by simp) x).hasFDerivAt)).fderiv
    rw [fderiv_comp x ((hFd s).differentiable (by simp) _) ((e s).differentiable.comp
      (hY.differentiable (by simp)) x),hy]
    rfl
  have hBD : Continuous B := by
    change Continuous (fun s=>B s)
    simp_rw [hD]
    exact (compL ℝ _ _ _).continuous₂.comp₂ hHH (derivative_path_eval_continuous (fderiv ℝ Y x))
  exact angular_coefficient_gaussian_split hK hn hA hr.le hr1 hgeom B H
    hBD.stronglyMeasurable hHH.stronglyMeasurable hB hHn gaussianInclusion gaussianInclusion_norm_le

end
end ColdStartV13.V13ScheduledAngularC
