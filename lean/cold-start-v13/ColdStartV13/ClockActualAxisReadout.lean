import ColdStartV13.ClockActualAxisWeightedWitness

namespace ColdStartV13.ClockActualAxisReadout

open Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.V13GainPhysicalRows
open ColdStartV13.GainAxisNativeJacobian ColdStartV13.GainAxisPhysicalWeightedWitness
open ColdStartV13.ClockFittedAllSlots
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "W" => V ι

omit [DecidableEq ι] in
/-- Native residual-Jacobian banks are exactly the two matrices
used in the skew inverse argument: centre sensitivity and normal
Jacobian minus its fixed identity part. -/
theorem axis_residual_native_read (T : W×W→W) (hT : ContDiff ℝ 1 T) (x w : W) :
    nativeJac (fun x w=>T (x,w)-w) none x w=centerJac T x w ∧
    nativeJac (fun x w=>T (x,w)-w) (some ()) x w =
      fderiv ℝ (fun w=>T (x,w)) w-ContinuousLinearMap.id ℝ W := by
  have hx : DifferentiableAt ℝ (fun b=>T (b,w)) x :=
    (hT.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero _
  have hw : DifferentiableAt ℝ (fun v=>T (x,v)) w :=
    (hT.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero _
  constructor
  · change fderiv ℝ (fun b=>T (b,w)-w) x=fderiv ℝ (fun b=>T (b,w)) x
    rw [fderiv_fun_sub hx (differentiableAt_const _),fderiv_fun_const,Pi.zero_apply,sub_zero]
  · change fderiv ℝ (fun v=>T (x,v)-id v) w=_
    rw [fderiv_fun_sub hw differentiableAt_id,fderiv_id]

omit [DecidableEq ι] in
private theorem d_sub_id (F : W→W→L[ℝ]W) (x u : W) (h : DifferentiableAt ℝ F x) :
    ColdStartV13.GainAxisWeightedInverse.d (fun w=>F w-ContinuousLinearMap.id ℝ W) x u =
      ColdStartV13.GainAxisWeightedInverse.d F x u := by
  change fderiv ℝ (fun w=>F w-ContinuousLinearMap.id ℝ W) x u = _
  rw [fderiv_fun_sub h (differentiableAt_const _),fderiv_fun_const,Pi.zero_apply,sub_zero]
  rfl

theorem b1_sub_id (F : W→W→L[ℝ]W) (x : W) (h : DifferentiableAt ℝ F x) :
    b1 (fun w=>F w-ContinuousLinearMap.id ℝ W) x = b1 F x := by
  funext w i j
  unfold b1
  rw [d_sub_id F x _ h]

theorem b2_sub_id (F : W→W→L[ℝ]W) (x : W) (h : Differentiable ℝ F) :
    b2 (fun w=>F w-ContinuousLinearMap.id ℝ W) x = b2 F x := by
  funext w i j
  unfold b2 ColdStartV13.GainAxisWeightedInverse.dd
  rw [funext (fun y=>d_sub_id F y _ (h y))]

/-- The full source endpoint (with its affine identity restored) is
analytic on both physical coordinates of the genuine S witness. -/
theorem actual_axis_solution_endpoint_smooth {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8) (S : (W×W)→ℝ→W)
    (hS : ∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t) :
    ContDiff ℝ ω (fun p=>S p s) := by
  obtain ⟨_,_,hP,_⟩ := actual_axis_solution_weighted_tests hk ha hr hr1 hU hsc hLip x₀
    hmode hs hs1 hSmall S hS (some () : Option Unit)
  let J := fun p : W×W=>includeBlock none p.1+includeBlock (some ()) p.2
  have hJ : ContDiff ℝ ω J :=
    ((includeBlock (ι:=ι) (none : Option Unit)).contDiff.comp contDiff_fst).add
      ((includeBlock (ι:=ι) (some ())).contDiff.comp contDiff_snd)
  have hx (p : W×W) : projectBlock none (J p)=p.1 := by
    apply PiLp.ext
    intro i
    simp [J]
  have hw (p : W×W) : projectBlock (some ()) (J p)=p.2 := by
    apply PiLp.ext
    intro i
    simp [J]
  have hField := (projectBlock (some ())).contDiff.comp (hP.comp hJ)
  have he : (fun p : W×W=>projectBlock (some ()) (includeBlock (some ())
      (S (projectBlock none (J p),projectBlock (some ()) (J p)) s-projectBlock (some ()) (J p)))) =
      fun p=>S p s-p.2 := by
    funext p
    rw [project_includeBlock,hx,hw,Prod.eta]
  have hField' : ContDiff ℝ ω (fun p=>S p s-p.2) := by
    rw [← he]
    exact hField
  have h := hField'.add contDiff_snd
  simpa only [sub_add_cancel] using h

end
end ColdStartV13.ClockActualAxisReadout
#print axioms ColdStartV13.ClockActualAxisReadout.axis_residual_native_read
#print axioms ColdStartV13.ClockActualAxisReadout.actual_axis_solution_endpoint_smooth
