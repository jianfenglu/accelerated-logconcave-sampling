import ColdStartV13.GainHeatPreheat
import ColdStartV13.GainHeatTiltLaw
import ColdStartV13.BLPairEnergy

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped Topology NNReal ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ForceMixing ColdStartV13.GaussianObservation
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.GainHeatPreheat ColdStartV13.GainHeatTiltLaw ColdStartV13.GainHeatTilt
open ColdStartV13.BLPairEnergy
open ColdStartV13.CurvatureBridge
open private gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz

namespace ColdStartV13.GainHeatCurvatureMixing

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
set_option maxHeartbeats 1600000 in
/-- Eq. (curvature-mixing) on the genuine observation law with the
manuscript's C¹, Lipschitz-gradient original target. A positive exact
preheat does not perturb the displayed centers, source distribution,
force, or either Hessian; it is only a way to reuse the proved smooth
Gibbs covariance identity and its anisotropic variance estimate. -/
theorem v13_gain_curvature_mixing {U : V ι→ℝ} {κ a r g s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : 0 < s) (hvar : s^2+g^2=1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (x : V ι) :
    let F := scaledPotential U a
    let μ := gibbs F
    let ρ := r*s
    let ν := (linearObservationJoint μ x r g s).fst
    let y := shiftedCenter x r g
    let Q := fun z => meanForce μ F ρ (y z)
    ((∫ z, Q z ∂ν) = meanForce μ F r x) ∧
    (∀ v w, (∫ z, smoothHessian μ ρ (y z) v w ∂ν) - smoothHessian μ r x v w =
      covariance (fun z => inner ℝ v (Q z)) (fun z => inner ℝ w (Q z)) ν) ∧
    (∀ v, covariance (fun z => inner ℝ v (Q z)) (fun z => inner ℝ v (Q z)) ν ≤
      (a*r^2)*smoothHessian μ r x v v) := by
  intro F μ ρ ν y Q
  let c := r*g
  let b := ρ/2
  let r' := Real.sqrt (r^2-b^2)
  let ρ' := Real.sqrt (ρ^2-b^2)
  let g' := c/r'
  let s' := ρ'/r'
  let P := smoothedPotential μ b
  let μ' := gibbs P
  let ν' := (linearObservationJoint μ' x r' g' s').fst
  let y' := shiftedCenter x r' g'
  let Q' := fun z => meanForce μ' P ρ' (y' z)
  have hs1 : s ≤ 1 := by nlinarith only [sq_nonneg g,hs,hvar]
  have hρ : 0 < ρ := mul_pos hr hs
  have hρr : ρ ≤ r := by dsimp [ρ]; exact (mul_le_mul_of_nonneg_left hs1 hr.le).trans_eq (mul_one r)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbr : b < r := (show b < ρ by dsimp [b]; linarith).trans_le hρr
  have hbρ : b < ρ := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := hbr.le.trans hr1
  have hrt : 0 < r^2-b^2 := by nlinarith only [mul_pos (sub_pos.mpr hbr) (add_pos hr hb)]
  have hρt : 0 < ρ^2-b^2 := by nlinarith only [mul_pos (sub_pos.mpr hbρ) (add_pos hρ hb)]
  have hr' : 0 < r' := Real.sqrt_pos.mpr hrt
  have hρ' : 0 < ρ' := Real.sqrt_pos.mpr hρt
  have hs' : 0 < s' := div_pos hρ' hr'
  have hrr : b^2+r'^2=r^2 := by
    dsimp [r']
    rw [Real.sq_sqrt hrt.le]
    ring
  have hρρ : b^2+ρ'^2=ρ^2 := by
    dsimp [ρ']
    rw [Real.sq_sqrt hρt.le]
    ring
  have hDist : ρ^2+c^2=r^2 := by
    dsimp [ρ,c]
    rw [mul_pow,mul_pow,← mul_add,hvar,mul_one]
  have hNewDist : ρ'^2+c^2=r'^2 := by linarith only [hrr,hρρ,hDist]
  have hvar' : s'^2+g'^2=1 := by
    dsimp [s',g']
    rw [div_pow,div_pow,← add_div,hNewDist,div_self (sq_pos_of_pos hr').ne']
  have hsρ' : r'*s' = ρ' := by dsimp [s']; field_simp
  have hgc' : r'*g' = c := by dsimp [g']; field_simp
  have hy : y' = y := by unfold y' y shiftedCenter; rw [hgc']
  have hUm := hU.differentiable one_ne_zero
  obtain ⟨hPr,hH,_⟩ := ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature
    hk ha hr hr1 hsc hUm hLip x₀ hmode
  let _ : IsProbabilityMeasure μ := hPr
  have hScale : ContDiff ℝ 1 (fun z : V ι => Real.sqrt a • z) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hScale
  have hFL := ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient hUm hLip (⟨a,ha.le⟩:ℝ≥0)
  have hFZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  obtain ⟨_,hPH,_⟩ := ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature
    hk ha hb hb1 hsc hUm hLip x₀ hmode
  have hP : ContDiff ℝ 2 P := smoothedPotential_contDiff μ hb
  have hZ : Integrable (fun z => Real.exp (-P z)) (volume : Measure (V ι)) := preheat_partition μ hb
  have hα : 0 < a/(κ+a) := by positivity
  have hPL := gradient_lipschitz_of_bounds hP hα.le ha.le hPH
  let _ : IsProbabilityMeasure μ' := gibbs_probability hZ
  have hFine : smoothedPotential μ' ρ' = smoothedPotential μ ρ := smoothedPotential_preheat μ hb hρ' hρ hρρ
  have hCoarse : smoothedPotential μ' r' = smoothedPotential μ r := smoothedPotential_preheat μ hb hr' hr hrr
  have hν : ν' = ν := by
    have hn := (gain_tilted_observation_eq_gibbs μ' x hr' hs' hvar').1
    have ho := (gain_tilted_observation_eq_gibbs μ x hr hs hvar).1
    change ν' = gibbs (tiltPotential (smoothedPotential μ' (r'*s')) x (r'*g')) at hn
    change ν = gibbs (tiltPotential (smoothedPotential μ ρ) x c) at ho
    rw [hsρ',hgc',hFine] at hn
    exact hn.trans ho.symm
  have hQ : Q' = Q := by
    unfold Q' Q
    rw [hy,funext (meanForce_eq_gradient_smoothed (hP.of_le (by norm_num)) hPL hZ hρ'),
      funext (meanForce_eq_gradient_smoothed hF hFL hFZ hρ),hFine]
  have hG₀ : meanForce μ' P r' x = meanForce μ F r x := by
    rw [meanForce_eq_gradient_smoothed (hP.of_le (by norm_num)) hPL hZ hr',
      meanForce_eq_gradient_smoothed hF hFL hFZ hr,hCoarse]
  have hHeld (z v w : V ι) :
      smoothHessian μ' ρ' (y' z) v w = smoothHessian μ ρ (y z) v w := by
    unfold smoothHessian
    rw [hy,hFine]
  have hHeld₀ (v w : V ι) : smoothHessian μ' r' x v w = smoothHessian μ r x v w := by
    unfold smoothHessian; rw [hCoarse]
  have hSmooth (v w : V ι) := scalar_gain_Gibbs_mixing hP hPL hZ x hr' hs' hvar' v w
  have hMean := (hSmooth 0 0).1
  rw [hsρ'] at hMean
  change (∫ z, Q' z ∂ν') = meanForce μ' P r' x at hMean
  rw [hν,hQ,hG₀] at hMean
  refine ⟨hMean,?_,?_⟩
  · intro v w
    have hM := (hSmooth v w).2.1
    rw [hsρ'] at hM
    change (∫ z, smoothHessian μ' ρ' (y' z) v w ∂ν')-smoothHessian μ' r' x v w =
      covariance (fun z => inner ℝ v (Q' z)) (fun z => inner ℝ w (Q' z)) ν' at hM
    simpa only [hν,hQ,hHeld,hHeld₀] using hM
  · intro v
    have hM := (hSmooth v v).2.2
    rw [hsρ'] at hM
    change covariance (fun z => inner ℝ v (Q' z)) (fun z => inner ℝ v (Q' z)) ν' ≤
      covariance (fun z => inner ℝ v (gradient P z)) (fun z => inner ℝ v (gradient P z)) (posterior μ' r' x) at hM
    rw [hν,hQ] at hM
    have hPM : (fun z => inner ℝ v (gradient P z)) = (fun z => fderiv ℝ P z v) := by
      funext z
      rw [real_inner_comm,inner_gradient_left]
    rw [hPM] at hM
    have hVar := smooth_force_variance hα hr' hP hPH hZ x v
    change covariance (fun z => fderiv ℝ P z v) (fun z => fderiv ℝ P z v) (posterior μ' r' x) ≤
      (a*r'^2)*smoothHessian μ' r' x v v at hVar
    rw [hHeld₀] at hVar
    have hH0 : 0 ≤ smoothHessian μ r x v v :=
      (mul_nonneg hα.le (sq_nonneg _)).trans (hH x v).1
    have hSr : r'^2 ≤ r^2 := by linarith only [hrr,sq_nonneg b]
    have hh := (hM.trans hVar).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSr ha.le) hH0)
    exact hh

omit [DecidableEq ι] in
theorem v13_gain_average_hessian_le {U : V ι→ℝ} {κ a r g s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : 0 < s) (hvar : s^2+g^2=1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (x v : V ι) :
    let μ := gibbs (scaledPotential U a)
    let ν := (linearObservationJoint μ x r g s).fst
    (∫ z, smoothHessian μ (r*s) (shiftedCenter x r g z) v v ∂ν) ≤
      (1+a*r^2)*smoothHessian μ r x v v := by
  intro μ ν
  have h := v13_gain_curvature_mixing hk ha hr hr1 hs hvar hU hsc hLip x₀ hmode x
  have h1 := h.2.1 v v
  have h2 := h.2.2 v
  change (∫ z, smoothHessian μ (r*s) (shiftedCenter x r g z) v v ∂ν) -
    smoothHessian μ r x v v = _ at h1
  rw [← h1] at h2
  rw [add_mul,one_mul]
  linarith only [h2]

end
end ColdStartV13.GainHeatCurvatureMixing
