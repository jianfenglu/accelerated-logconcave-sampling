import ColdStartV13.ForceContinuity
import ColdStartV13.SmoothGibbsCurvature

/-!
# Spatial Lipschitz estimate for the true gain vector field

Use the deterministic smoothed-Hessian upper bound to control the
spatial vector field. Together with joint continuity, this supplies
the main local Picard–Lindelöf hypotheses. This file does not assert
existence, uniqueness, or marginal identification of the flow.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.ForceMixing ColdStartV13.GainPath
open ColdStartV13.CurvatureBridge
open scoped NNReal

namespace ColdStartV13.GainFieldLipschitz

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

omit [MeasurableSpace E] [BorelSpace E] in
/-- Polarization converts the two-sided quadratic bounds on the real
symmetric Hessian to the same global Lipschitz bound for its gradient.
This is the gradient version of the derivative estimate used in
SmoothGibbsCurvature. -/
private theorem gradient_lipschitz_of_bounds {F : E → ℝ} {α β : ℝ}
    (hF : ContDiff ℝ 2 F) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hH : HessianBounds F α β) :
    LipschitzWith (⟨β,hβ⟩:ℝ≥0) (gradient F) := by
  have hD : LipschitzWith (⟨β,hβ⟩:ℝ≥0) (fderiv ℝ F) := by
    apply lipschitzWith_of_nnnorm_fderiv_le
      (hF.fderiv_right (m := 1) (by norm_num)).differentiable_one
    intro x
    let Q := fderiv ℝ (fderiv ℝ F) x
    have hsym (u v : E) : Q u v = Q v u :=
      (hF.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq u v
    have hunit (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖Q u v‖ ≤ β := by
      have he : Q (u+v) (u+v) - Q (u-v) (u-v) = 4*Q u v := by
        simp only [map_add, map_sub, add_apply, sub_apply, hsym v u]
        ring
      have hn := parallelogram_law_with_norm ℝ u v
      rw [hu, hv] at hn
      have h₁ : 0 ≤ Q (u+v) (u+v) := (by positivity : 0 ≤ α*‖u+v‖^2).trans (hH x (u+v)).1
      have h₂ : 0 ≤ Q (u-v) (u-v) := (by positivity : 0 ≤ α*‖u-v‖^2).trans (hH x (u-v)).1
      have h₃ := (hH x (u+v)).2
      have h₄ := (hH x (u-v)).2
      change Q (u+v) (u+v) ≤ _ at h₃
      change Q (u-v) (u-v) ≤ _ at h₄
      have hb := congrArg (β*·) hn
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [he,h₁,h₂,h₃,h₄,hb]
    change ‖Q‖ ≤ β
    apply ContinuousLinearMap.opNorm_le_bound _ hβ
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    by_cases hu : u = 0
    · simp [hu]
    by_cases hv : v = 0
    · simp [hv]
    have hun := norm_pos_iff.mpr hu
    have hvn := norm_pos_iff.mpr hv
    have ht := hunit (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)
      (by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hun.ne'])
      (by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hvn.ne'])
    simp only [map_smul, smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _))] at ht
    calc
      ‖Q u v‖ = ‖u‖ * ‖v‖ * (‖v‖⁻¹ * (‖u‖⁻¹ * ‖Q u v‖)) := by
        field_simp [hun.ne', hvn.ne']
      _ ≤ ‖u‖ * ‖v‖ * β := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = β * ‖u‖ * ‖v‖ := by ring
  have hE : gradient F = (toDual ℝ E).symm ∘ fderiv ℝ F := by
    funext x
    apply (toDual ℝ E).injective
    change toDual ℝ E (gradient F x) = toDual ℝ E ((toDual ℝ E).symm (fderiv ℝ F x))
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact congrFun (@toDual_comp_gradient ℝ E _ _ _ _ F) x
  rw [hE]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact ((toDual ℝ E).symm.isometry.dist_eq _ _).trans_le (hD.dist_le_mul x y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
noncomputable def centerLinear (r : ℝ) (g : Gain) : E×E →L[ℝ] E :=
  (r*g.1) • ContinuousLinearMap.fst ℝ E E + (r*g.2) • ContinuousLinearMap.snd ℝ E E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
noncomputable def velocityLinear (r : ℝ) (v : Gain) : E →L[ℝ] E×E :=
  ((-r*v.1) • ContinuousLinearMap.id ℝ E).prod ((-r*v.2) • ContinuousLinearMap.id ℝ E)

/-- An operator-norm bound for the spatial Lipschitz constant of the true
two-row velocity at any fixed interior gain. The Hessian premise refers
to the actual smoothed Gibbs law, not to an abstract force. -/
theorem gainField_lipschitz_of_curvature {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r : ℝ} (hr : 0 < r) {g : Gain} (hg : g ∈ disk) (v : Gain)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hH : HessianBounds (smoothedPotential (gibbs F) (r*radius g)) α β) :
    let μ := gibbs F
    let A := centerLinear (E:=E) r g
    let D := velocityLinear (E:=E) r v
    LipschitzWith (‖D‖₊ * ⟨β,hβ⟩ * ‖A‖₊)
      (fun z => (v.1 • (-r • pairForce μ F r x g z),v.2 • (-r • pairForce μ F r x g z))) := by
  intro μ A D
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  have hs : 0 < r*radius g := mul_pos hr (Real.sqrt_pos.mpr (sub_pos.mpr hg))
  have hP := smoothedPotential_contDiff μ hs
  have hG := gradient_lipschitz_of_bounds hP hα hβ hH
  have hC : LipschitzWith ‖A‖₊ (fun z => x + A z) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    simpa [dist_eq_norm] using A.lipschitzWith.dist_le_mul u v
  have hQ : LipschitzWith (‖D‖₊ * ⟨β,hβ⟩ * ‖A‖₊)
      (D ∘ gradient (smoothedPotential μ (r*radius g)) ∘ fun z => x + A z) := by
    convert D.lipschitzWith.comp (hG.comp hC) using 1
    apply NNReal.eq
    change (‖D‖ * β)*‖A‖ = ‖D‖*(β*‖A‖)
    exact mul_assoc _ _ _
  convert hQ using 1
  funext z
  have hc : x + A z = x + r • (g.1 • z.1 + g.2 • z.2) := by
    simp [A, centerLinear, smul_add, smul_smul]
  rw [pairForce, meanForce_eq_gradient_smoothed hF hL hZ hs, Function.comp_apply,
    Function.comp_apply, hc]
  simp [μ, D, velocityLinear, smul_smul, mul_comm v.1, mul_comm v.2]


omit [MeasurableSpace E] [BorelSpace E] in
private theorem scaled_gradient {U : E → ℝ} (hU : Differentiable ℝ U)
    (a : ℝ) (x : E) :
    gradient (scaledPotential U a) x = Real.sqrt a • gradient U (Real.sqrt a • x) := by
  have hD : fderiv ℝ (scaledPotential U a) x = Real.sqrt a • fderiv ℝ U (Real.sqrt a • x) := by
    have h := (hU (Real.sqrt a • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (Real.sqrt a))
    convert h.fderiv using 1
    · rfl
    · ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  apply (toDual ℝ E).injective
  rw [map_smul]
  rw [show toDual ℝ E (gradient (scaledPotential U a) x) =
      fderiv ℝ (scaledPotential U a) x from congrFun (@toDual_comp_gradient ℝ E _ _ _ _ (scaledPotential U a)) x,
    show toDual ℝ E (gradient U (Real.sqrt a • x)) =
      fderiv ℝ U (Real.sqrt a • x) from congrFun (@toDual_comp_gradient ℝ E _ _ _ _ U) _]
  exact hD

omit [MeasurableSpace E] [BorelSpace E] in
theorem lipschitz_scaled_gradient {U : E → ℝ} (hU : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖) (a : ℝ≥0) :
    LipschitzWith a (gradient (scaledPotential U a)) := by
  have hU' (x y : E) : ‖gradient U x - gradient U y‖ ≤ ‖x-y‖ := by
    have hx := congrFun (@toDual_comp_gradient ℝ E _ _ _ _ U) x
    have hy := congrFun (@toDual_comp_gradient ℝ E _ _ _ _ U) y
    change toDual ℝ E (gradient U x) = _ at hx
    change toDual ℝ E (gradient U y) = _ at hy
    rw [← (toDual ℝ E).norm_map, map_sub, hx, hy]
    exact hLip x y
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  let s := Real.sqrt (a:ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = (a:ℝ) := Real.sq_sqrt a.coe_nonneg
  rw [dist_eq_norm, scaled_gradient hU a x, scaled_gradient hU a y, ← smul_sub, norm_smul,
    dist_eq_norm, Real.norm_of_nonneg hs]
  have h := hU' (s • x) (s • y)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs] at h
  exact (mul_le_mul_of_nonneg_left h hs).trans_eq (by rw [← hs2]; ring)

/-- The manuscript's normalized strongly convex input assumptions discharge
the spatial Lipschitz bound for the actual gain-field force; no Hessian of
the input is required. -/
theorem v13_gainField_space_lipschitz {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x)
    (x : E) {g : Gain} (hg : g ∈ disk) (v : Gain) :
    let F := scaledPotential U a
    let μ := gibbs F
    let A := centerLinear (E:=E) r g
    let D := velocityLinear (E:=E) r v
    LipschitzWith (‖D‖₊ * ⟨a,ha.le⟩ * ‖A‖₊)
      (fun z => (v.1 • (-r • pairForce μ F r x g z),v.2 • (-r • pairForce μ F r x g z))) := by
  intro F μ A D
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hd := hU.differentiable (by norm_num)
  have hF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hL : LipschitzWith (⟨a,ha.le⟩:ℝ≥0) (gradient F) :=
    lipschitz_scaled_gradient hd hLip ⟨a,ha.le⟩
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  have hs : 0 < radius g := Real.sqrt_pos.mpr (sub_pos.mpr hg)
  have hs1 : radius g ≤ 1 := by
    simpa [radius] using Real.sqrt_le_sqrt
      (show 1 - (g.1^2+g.2^2) ≤ (1:ℝ) by nlinarith [sq_nonneg g.1, sq_nonneg g.2])
  have hr' : 0 < r*radius g := mul_pos hr hs
  have hr'1 : r*radius g ≤ 1 := (mul_le_mul hr1 hs1 hs.le zero_le_one).trans_eq (by norm_num)
  have hCurv := SmoothGibbsCurvature.v13_normalized_posterior_curvature hk ha hr' hr'1 hsc hd hLip x₀ hmode
  exact gainField_lipschitz_of_curvature hF hL hZ x hr hg v (by positivity) ha.le hCurv.2.1


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem centerLinear_bound (r : ℝ) {g : Gain} (hg : g ∈ disk) :
    ‖centerLinear (E:=E) r g‖ ≤ 2 * ‖r‖ := by
  have hDisk : g.1^2 + g.2^2 < 1 := hg
  have h1 : ‖g.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [hDisk, sq_nonneg g.2, sq_nonneg (g.1-1), sq_nonneg (g.1+1)]
  have h2 : ‖g.2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [hDisk, sq_nonneg g.1, sq_nonneg (g.2-1), sq_nonneg (g.2+1)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hnorm₁ : ‖(r*g.1) • z.1‖ ≤ ‖r‖*‖z‖ := by
    rw [norm_smul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa using mul_le_mul h1 (norm_fst_le z) (norm_nonneg _) zero_le_one
  have hnorm₂ : ‖(r*g.2) • z.2‖ ≤ ‖r‖*‖z‖ := by
    rw [norm_smul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa using mul_le_mul h2 (norm_snd_le z) (norm_nonneg _) zero_le_one
  change ‖(r*g.1) • z.1 + (r*g.2) • z.2‖ ≤ _
  exact ((norm_add_le _ _).trans (add_le_add hnorm₁ hnorm₂)).trans_eq (by ring)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem velocityLinear_bound (r : ℝ) (v : Gain) :
    ‖velocityLinear (E:=E) r v‖ ≤ ‖r‖ * ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖((-r*v.1) • z,(-r*v.2) • z)‖ ≤ _
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [norm_smul, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)) (norm_nonneg _)
  · rw [norm_smul, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _)) (norm_nonneg _)

/-- A gain-independent spatial Lipschitz estimate on the whole open unit
gain disk. Uniformity in time follows by locally bounding the gain
derivative of a C¹ path. -/
theorem v13_gainField_space_uniform {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x)
    (x : E) {g : Gain} (hg : g ∈ disk) (v : Gain) :
    let F := scaledPotential U a
    let μ := gibbs F
    LipschitzWith (2 * ‖r‖₊^2 * ⟨a,ha.le⟩ * ‖v‖₊)
      (fun z => (v.1 • (-r • pairForce μ F r x g z),v.2 • (-r • pairForce μ F r x g z))) := by
  apply LipschitzWith.weaken (v13_gainField_space_lipschitz hk ha hr hr1 hU hsc hLip x₀ hmode x hg v)
  have hV := velocityLinear_bound (E:=E) r v
  have hC := centerLinear_bound (E:=E) r hg
  exact_mod_cast show ‖velocityLinear (E:=E) r v‖ * a * ‖centerLinear (E:=E) r g‖ ≤
      2 * ‖r‖^2 * a * ‖v‖ from
    (mul_le_mul (mul_le_mul_of_nonneg_right hV ha.le) hC
      (ContinuousLinearMap.opNorm_nonneg _) (by positivity)).trans_eq (by ring)

end
end ColdStartV13.GainFieldLipschitz
