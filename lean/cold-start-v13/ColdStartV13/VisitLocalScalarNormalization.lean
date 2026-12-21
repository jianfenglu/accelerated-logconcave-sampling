import ColdStartV13.VisitObservationBochner
import ColdStartV13.VisitInitialInteriorSecondPrice
namespace ColdStartV13.VisitLocalScalarNormalization
open MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.GaussianObservation ColdStartV13.GaussianConvolution ColdStartV13.GaussianSobolev
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge ColdStartV13.VisitObservationBochner
open private ColdStartV13.GainFieldLipschitz.scaled_gradient from ColdStartV13.GainFieldLipschitz
open scoped ContDiff Topology NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι

omit [DecidableEq ι] in
private theorem smooth_rescale {U:E→ℝ} {a r s:ℝ} (ha:0<a) (hr:0<r) (hs:0<s)
    (hU:Continuous U) (hZ:Integrable (fun z=>Real.exp (-U z)) volume) :
    ∃ C:ℝ, smoothedPotential (gibbs (scaledPotential U (a*r^2))) s=
      fun y:E=>smoothedPotential (gibbs (scaledPotential U a)) (r*s) (r • y)+C := by
  let k:=fun t:ℝ=>Real.log (partition U)+Real.log 1-Real.log (gaussPrefactor E (t^2))
  refine ⟨k s-k (r*s),?_⟩
  have h1:=smoothedPotential_normalized_eq hU hZ (show 0<a*r^2 by positivity) hs (show 0<(1:ℝ) by norm_num)
  have h2:=smoothedPotential_normalized_eq hU hZ ha (mul_pos hr hs) (show 0<(1:ℝ) by norm_num)
  rw [h1,h2]
  funext y
  have hsp:Real.sqrt (a*r^2) • y=Real.sqrt a • (r • y) := by rw [Real.sqrt_mul ha.le,Real.sqrt_sq hr.le,smul_smul]
  rw [show a*r^2*s^2=a*(r*s)^2 from by ring,hsp]
  dsimp only [k];ring

omit [DecidableEq ι] in
/-- Scalar horizontal change of scale in the actual smoothed C¹
force. It holds for all spatial points and all smoothing widths, not
merely as an equality in law or up to an unspecified multiplying factor. -/
theorem force_rescale {U:E→ℝ} {κ:ℝ} {a:ℝ≥0} (hk:1≤κ) (ha:0<a)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ p q, ‖fderiv ℝ U p-fderiv ℝ U q‖≤‖p-q‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) {r s:ℝ} (hr:0<r) (hs:0<s) (y:E):
    let F:=scaledPotential U a
    let H:=scaledPotential U ((a:ℝ)*r^2)
    meanForce (gibbs H) H s y=r • meanForce (gibbs F) F (r*s) (r • y) := by
  intro F H
  let a':ℝ≥0:=⟨(a:ℝ)*r^2,by positivity⟩
  have ha':0<(a':ℝ):=mul_pos (show 0<(a:ℝ) from ha) (sq_pos_of_pos hr)
  have hZ:=gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode
  have hF:ContDiff ℝ 1 F:=hU.comp (show ContDiff ℝ 1 (fun p:E=>Real.sqrt (a:ℝ) • p) by fun_prop)
  have hH:ContDiff ℝ 1 H:=hU.comp (show ContDiff ℝ 1 (fun p:E=>Real.sqrt (a':ℝ) • p) by fun_prop)
  have hZF:=scaled_integrable (show 0<(a:ℝ) from ha) hZ
  have hZH:=scaled_integrable ha' hZ
  let : IsProbabilityMeasure (gibbs F):=gibbs_probability hZF
  have hL:=GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a
  have hL':=GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a'
  rw [meanForce_eq_gradient_smoothed hH hL' hZH hs,meanForce_eq_gradient_smoothed hF hL hZF (mul_pos hr hs)]
  obtain ⟨C,hC⟩:=smooth_rescale (show 0<(a:ℝ) from ha) hr hs hU.continuous hZ
  let Φ:=smoothedPotential (gibbs F) (r*s)
  have hφ:ContDiff ℝ 2 Φ:=smoothedPotential_contDiff _ (mul_pos hr hs)
  change gradient (smoothedPotential (gibbs (scaledPotential U ((a:ℝ)*r^2))) s) y=r • gradient Φ (r • y)
  rw [hC]
  have hg: gradient (fun x:E=>Φ (r • x)+C) y=gradient (fun x:E=>Φ (r • x)) y:=by
    unfold gradient;rw [fderiv_add_const]
  rw [hg]
  have Hs:=ColdStartV13.GainFieldLipschitz.scaled_gradient (hφ.differentiable (by norm_num)) (r^2) y
  have hscale:scaledPotential Φ (r^2)=(fun x:E=>Φ (r • x)):=by funext x;unfold scaledPotential;rw [Real.sqrt_sq hr.le]
  simpa only [hscale,Real.sqrt_sq hr.le] using Hs

omit [DecidableEq ι] in
private theorem shift_gibbs {W:E→ℝ} (h:Integrable (fun x=>Real.exp (-W x)) volume) (c:ℝ):
    gibbs (fun z=>W z+c)=gibbs W:=by
  let : IsProbabilityMeasure (gibbs W):=gibbs_probability h
  have H:=tilted_tilted (μ:=(volume:Measure E)) (f:=fun z=>-W z) h (fun _=>-c)
  have he:(fun z:E=>-W z)+(fun _=>-c)=(fun z=>-(W z+c)):=by funext z;change -W z+ -c=-(W z+c);ring
  rw [he] at H
  exact H.symm.trans (tilted_const (gibbs W) (-c))

omit [DecidableEq ι] in
/-- The noise-coordinate law itself is unchanged when the physical
scale is normalized to one. This permits direct transport of exact
L² bounds without any Gaussian density-ratio comparison. -/
theorem observation_rescale {U:E→ℝ} {κ:ℝ} {a:ℝ≥0} (hk:1≤κ) (ha:0<a)
    (hU:ContDiff ℝ 1 U) (hc:StrongConvexOn univ κ⁻¹ U)
    (x₀:E) (hm:∀ x,U x₀≤U x) (X:E) {r s g:ℝ} (hr:0<r) (hs:0<s) (hg:s^2+g^2=1):
    let F:=scaledPotential U a
    let H:=scaledPotential U ((a:ℝ)*r^2)
    (linearObservationJoint (gibbs H) (r⁻¹ • X) 1 g s).fst=(linearObservationJoint (gibbs F) X r g s).fst:=by
  intro F H
  have hZU:=gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hc hU.continuous x₀ hm
  let : IsProbabilityMeasure (gibbs F):=gibbs_probability (scaled_integrable (show 0<(a:ℝ) from ha) hZU)
  let : IsProbabilityMeasure (gibbs H):=gibbs_probability (scaled_integrable (show 0<(a:ℝ)*r^2 by positivity) hZU)
  obtain ⟨C,hC⟩:=smooth_rescale (show 0<(a:ℝ) from ha) hr hs hU.continuous hZU
  let W:=fun z:E=>‖z‖^2/2+smoothedPotential (gibbs F) (r*s) (shiftedCenter X r g z)
  have h1:=observation_gibbs (gibbs H) (r⁻¹ • X) zero_lt_one hs hg
  have h2:=observation_gibbs (gibbs F) X hr hs hg
  rw [h1.2,h2.2]
  convert shift_gibbs h2.1 C using 1
  congr 1;funext z
  change ‖z‖^2/2+smoothedPotential (gibbs (scaledPotential U ((a:ℝ)*r^2))) (1*s) (shiftedCenter (r⁻¹ • X) 1 g z)=_
  have hx:r • shiftedCenter (r⁻¹ • X) 1 g z=shiftedCenter X r g z := by
    simp [shiftedCenter,smul_add,smul_smul,hr.ne']
  rw [one_mul,hC]
  change ‖z‖^2/2+(smoothedPotential (gibbs F) (r*s) (r • shiftedCenter (r⁻¹ • X) 1 g z)+C)=_
  rw [hx];ring

end
end ColdStartV13.VisitLocalScalarNormalization
#print axioms ColdStartV13.VisitLocalScalarNormalization.force_rescale
#print axioms ColdStartV13.VisitLocalScalarNormalization.observation_rescale

