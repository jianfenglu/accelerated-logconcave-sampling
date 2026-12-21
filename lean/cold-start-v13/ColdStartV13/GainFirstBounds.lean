import ColdStartV13.GainActualForwardClock
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! First derivative force bounds for the actual scalar gain. The center
response is bounded directly by one-sided dissipativity, not by an
exponential stability estimate. -/

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.ForceMixing ColdStartV13.GainActualForwardClock
open ColdStartV13.GainSkewScalar ColdStartV13.CurvatureBridge

namespace ColdStartV13.GainFirstBounds

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_growth_of_inner_deriv_le {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (x x' : ℝ→E) (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (x' t) (Icc 0 T) t)
    (hD : ∀ t ∈ Icc 0 T, inner ℝ (x t) (x' t) ≤ K*‖x t‖)
    (t : ℝ) (ht : t ∈ Icc 0 T) : ‖x t‖ ≤ ‖x 0‖+K*t := by
  have hC : ContinuousOn x (Icc 0 T) := fun u hu => (hx u hu).continuousWithinAt
  have hr (ε : ℝ) (hε : 0 < ε) :
      Real.sqrt (‖x t‖^2+ε) ≤ Real.sqrt (‖x 0‖^2+ε)+K*t := by
    let f := fun u => Real.sqrt (‖x u‖^2+ε)-K*u
    have hF : ContinuousOn f (Icc 0 T) := by
      exact (Real.continuous_sqrt.comp_continuousOn ((hC.norm.pow 2).add
        continuousOn_const)).sub (continuousOn_const.mul continuousOn_id)
    have hdiff (u : ℝ) (hu : u ∈ interior (Icc (0:ℝ) T)) :
        HasDerivWithinAt f (inner ℝ (x u) (x' u)/Real.sqrt (‖x u‖^2+ε)-K)
          (interior (Icc (0:ℝ) T)) u := by
      rw [interior_Icc] at hu
      have h := (hx u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
      have hh := (h.norm_sq.add_const ε).sqrt (by positivity)
      have hh' := hh.sub ((hasDerivAt_id u).const_mul K)
      refine hh'.hasDerivWithinAt.congr_deriv ?_
      have hden : Real.sqrt (‖x u‖^2+ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
    have hdec (u : ℝ) (hu : u ∈ interior (Icc (0:ℝ) T)) :
        inner ℝ (x u) (x' u)/Real.sqrt (‖x u‖^2+ε)-K ≤ 0 := by
      have hP : 0 < Real.sqrt (‖x u‖^2+ε) := Real.sqrt_pos.mpr (by positivity)
      have hQ : ‖x u‖ ≤ Real.sqrt (‖x u‖^2+ε) := by
        simpa only [Real.sqrt_sq (norm_nonneg _)] using
          Real.sqrt_le_sqrt (show ‖x u‖^2 ≤ ‖x u‖^2+ε by linarith)
      exact sub_nonpos.mpr ((div_le_iff₀ hP).mpr
        ((hD u (interior_subset hu)).trans (mul_le_mul_of_nonneg_left hQ hK)))
    have h := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hF hdiff hdec)
      (left_mem_Icc.mpr hT.le) ht ht.1
    change Real.sqrt (‖x t‖^2+ε)-K*t ≤ Real.sqrt (‖x 0‖^2+ε)-K*0 at h
    linarith
  have hL : Tendsto (fun ε : ℝ => Real.sqrt (‖x t‖^2+ε)) (𝓝[>] 0)
      (𝓝 (‖x t‖)) := by
    have hC' : Continuous (fun ε : ℝ => Real.sqrt (‖x t‖^2+ε)) := by fun_prop
    have h := (hC'.continuousAt (x:=(0:ℝ))).continuousWithinAt (s:=Ioi (0:ℝ))
    change Tendsto _ _ (𝓝 (Real.sqrt (‖x t‖^2+0))) at h
    simpa only [add_zero,Real.sqrt_sq (norm_nonneg _)] using h
  have hR : Tendsto (fun ε : ℝ => Real.sqrt (‖x 0‖^2+ε)+K*t) (𝓝[>] 0)
      (𝓝 (‖x 0‖+K*t)) := by
    have hC' : Continuous (fun ε : ℝ => Real.sqrt (‖x 0‖^2+ε)+K*t) := by fun_prop
    have h := (hC'.continuousAt (x:=(0:ℝ))).continuousWithinAt (s:=Ioi (0:ℝ))
    change Tendsto _ _ (𝓝 (Real.sqrt (‖x 0‖^2+0)+K*t)) at h
    simpa only [add_zero,Real.sqrt_sq (norm_nonneg _)] using h
  exact le_of_tendsto_of_tendsto hL hR (eventually_nhdsWithin_of_forall (fun ε hε => hr ε hε))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem center_contraction {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (F : ℝ→E→E) (a : ℝ≥0)
    (hm : ∀ t ∈ Icc 0 T, ∀ x y, 0 ≤ inner ℝ (x-y) (F t x-F t y))
    (hL : ∀ t ∈ Icc 0 T, LipschitzWith a (F t))
    (A : ℝ→E→E→E) (hA₀ : ∀ x w, A 0 x w = w)
    (hA : ∀ t ∈ Icc 0 T, ∀ x w, HasDerivWithinAt (fun u => A u x w)
      (-r • F t (x+(r*t) • A t x w)) (Icc 0 T) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x y w : E) :
    ‖A t x w - A t y w‖ ≤ r*a*t*‖x-y‖ := by
  let d := fun u => A u x w-A u y w
  let v := fun u => -r • F u (x+(r*u) • A u x w) - (-r • F u (y+(r*u) • A u y w))
  let K := r*(a:ℝ)*‖x-y‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD (u : ℝ) (hu : u ∈ Icc 0 T) : inner ℝ (d u) (v u) ≤ K*‖d u‖ := by
    let z := x+(r*u) • A u y w
    let p := x+(r*u) • A u x w
    let q := y+(r*u) • A u y w
    have hpz : p-z = (r*u) • d u := by dsimp [p,z,d]; rw [add_sub_add_left_eq_sub,smul_sub]
    have hterm₁ : 0 ≤ inner ℝ (d u) (F u p-F u z) := by
      by_cases h0 : u = 0
      · simp [p,z,h0]
      have hu' : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm h0)
      have h := hm u hu p z
      rw [hpz,real_inner_smul_left] at h
      exact nonneg_of_mul_nonneg_right h (mul_pos hr hu')
    have hzq : z-q = x-y := by dsimp [z,q]; abel
    have hs := (hL u hu).dist_le_mul z q
    rw [dist_eq_norm,dist_eq_norm,hzq] at hs
    have hterm₂ : -((a:ℝ)*‖x-y‖*‖d u‖) ≤ inner ℝ (d u) (F u z-F u q) := by
      have hh := (norm_inner_le_norm (𝕜:=ℝ) (d u) (F u z-F u q)).trans
        (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
      rw [Real.norm_eq_abs,abs_le] at hh
      linarith [hh.1]
    have hE : v u = -r • ((F u p-F u z)+(F u z-F u q)) := by
      dsimp [v,p,q]; rw [← smul_sub]; congr 1; abel
    rw [hE,real_inner_smul_right,inner_add_right]
    dsimp [K]
    nlinarith [mul_le_mul_of_nonneg_left hterm₂ hr.le,mul_nonneg hr.le hterm₁]
  have hh := norm_growth_of_inner_deriv_le hT hK d v
    (fun u hu => (hA u hu x w).sub (hA u hu y w)) hD t ht
  have h₀ : d 0 = 0 := by simp [d,hA₀]
  rw [h₀,norm_zero,zero_add] at hh
  exact hh.trans_eq (by dsimp [K]; ring)

omit [MeasurableSpace E] [BorelSpace E] in
theorem gradient_monotone_of_hessian_nonneg {V : E→ℝ} (hV : ContDiff ℝ 2 V)
    (hH : ∀ x u, 0 ≤ fderiv ℝ (fderiv ℝ V) x u u) (x y : E) :
    0 ≤ inner ℝ (x-y) (gradient V x-gradient V y) := by
  let d := x-y
  let line := fun t : ℝ => y+t • d
  let f := fun t => fderiv ℝ V (line t) d
  let D := (ContinuousLinearMap.apply ℝ ℝ d)
  have hh := (hV.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hder (t : ℝ) : HasDerivAt f (fderiv ℝ (fderiv ℝ V) (line t) d d) t := by
    have hL : HasDerivAt line d t := by
      have h := (((hasDerivAt_id t).smul_const d).const_add y)
      exact h.congr_deriv (one_smul ℝ d)
    exact D.hasFDerivAt.comp_hasDerivAt t ((hh (line t)).hasFDerivAt.comp_hasDerivAt t hL)
  have hm := monotone_of_hasDerivAt_nonneg hder (fun t => hH (line t) d)
  have hz : f 0 ≤ f 1 := hm (by norm_num : (0:ℝ) ≤ 1)
  have h0 : line 0 = y := by simp [line]
  have h1 : line 1 = x := by simp [line,d]
  change fderiv ℝ V (line 0) d ≤ fderiv ℝ V (line 1) d at hz
  rw [h0,h1] at hz
  change 0 ≤ inner ℝ d (gradient V x-gradient V y)
  rw [inner_sub_right,real_inner_comm (gradient V x) d,real_inner_comm (gradient V y) d]
  change 0 ≤ inner ℝ ((toDual ℝ E).symm (fderiv ℝ V x)) d -
      inner ℝ ((toDual ℝ E).symm (fderiv ℝ V y)) d
  simpa only [toDual_symm_apply,sub_nonneg] using hz

set_option maxHeartbeats 600000 in
/-- Exact first-order scale `‖D_x A_t‖ ≤ r a t` for the physical scalar
gain law. In particular the terminal forward angular impulse has the
same (rather than exponential) center Lipschitz scale. -/
theorem v13_center_read_norm_bound {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (A : ℝ→E→E→E) (hA₀ : ∀ x w, A 0 x w = w)
    (hA : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u x w)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r x t (A t x w))
      (Icc 0 s) t) :
    ∀ t ∈ Icc 0 s, ∀ x w,
      ‖fderiv ℝ (fun y => A t y w) x‖ ≤ r*a*t := by
  let F := scaledPotential U a
  let μ := gibbs F
  let K : ℝ≥0 := ⟨a,ha.le⟩
  let f := meanForce μ F
  let q := fun v : ℝ => r*Real.sqrt (1-v^2)
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have hFL : LipschitzWith K (gradient F) :=
    ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip K
  have hq (t : ℝ) (ht : t ∈ Icc 0 s) : 0 < q t ∧ q t ≤ 1 := by
    have hp : 0 < 1-t^2 := by
      nlinarith [mul_pos (show 0 < 1-t from sub_pos.mpr (ht.2.trans_lt hs1))
        (show 0 < 1+t by linarith [ht.1])]
    exact ⟨mul_pos hr (Real.sqrt_pos.mpr hp),
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by nlinarith : 1-t^2 ≤ 1)) hr.le).trans_eq
        (mul_one _)).trans hr1⟩
  have hG (t : ℝ) (ht : t ∈ Icc 0 s) : f (q t) = gradient (smoothedPotential μ (q t)) :=
    funext (meanForce_eq_gradient_smoothed hF hFL hZ (hq t ht).1)
  have hHm (t : ℝ) (ht : t ∈ Icc 0 s) :
      ∀ x y, 0 ≤ inner ℝ (x-y) (f (q t) x-f (q t) y) := by
    have hcurv := ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature
      hk ha (hq t ht).1 (hq t ht).2 hsc (hU.differentiable one_ne_zero) hLip x₀ hmode
    rw [hG t ht]
    refine gradient_monotone_of_hessian_nonneg (smoothedPotential_contDiff μ (hq t ht).1)
      (fun x u => ?_)
    exact (show 0 ≤ a/(κ+a)*‖u‖^2 by positivity).trans (hcurv.2.1 x u).1
  have hKL (t : ℝ) (ht : t ∈ Icc 0 s) : LipschitzWith K (f (q t)) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode _ (hq t ht).1 (hq t ht).2
  intro t ht x w
  let L : ℝ≥0 := ⟨r*a*t,mul_nonneg (mul_nonneg hr.le ha.le) ht.1⟩
  have hCL : LipschitzWith L (fun y => A t y w) := by
    apply LipschitzWith.of_dist_le_mul
    intro c d
    rw [dist_eq_norm,dist_eq_norm]
    change ‖A t c w-A t d w‖ ≤ r*a*t*‖c-d‖
    exact center_contraction hs hr (fun t => f (q t)) K hHm hKL A hA₀ hA t ht c d w
  exact norm_fderiv_le_of_lipschitz ℝ hCL

set_option maxHeartbeats 600000 in
/-- First angular force derivative bound on the exact forward-clock
read: after the first vertical reveal its slope is the physical
center derivative, with the moving scalar response included. -/
theorem v13_angular_force_slope_norm_bound {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (A : ℝ→E→E→E) (hA₀ : ∀ x w, A 0 x w = w)
    (hA : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u x w)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r x t (A t x w))
      (Icc 0 s) t)
    (hA₁ : ∀ t ∈ Icc 0 s, ∀ w, Differentiable ℝ (fun x => A t x w)) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    ∀ t ∈ Icc 0 s, ∀ x w g,
      ‖r • (fderiv ℝ (fun y => f (r*Real.sqrt (1-t^2)) (y+(r*t) • A t y w)) x) g‖ ≤
        r*a*(1+a*(r*t)^2)*‖g‖ := by
  intro F f t ht x w g
  let p := fun y => y+(r*t) • A t y w
  let P := fderiv ℝ (fun y => A t y w) x
  let q := r*Real.sqrt (1-t^2)
  have ht0 : 0 ≤ t := ht.1
  have hq : 0 < q := by
    apply mul_pos hr (Real.sqrt_pos.mpr _)
    nlinarith [mul_pos (show 0 < 1-t from sub_pos.mpr (ht.2.trans_lt hs1))
      (show 0 < 1+t by linarith)]
  have hq1 : q ≤ 1 :=
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by nlinarith : 1-t^2 ≤ 1)) hr.le).trans_eq
      (mul_one _)).trans hr1
  have hL := actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq hq1
  have hf : DifferentiableAt ℝ (f q) (p x) := by
    have hf' : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)) :=
      actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
    have hJ : DifferentiableAt ℝ (fun y : E => (q,y)) (p x) := by fun_prop
    exact (((hf' (q,p x) ⟨hq,mem_univ _⟩).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hq,mem_univ _⟩)).differentiableAt one_ne_zero).comp (p x) hJ
  have hP : ‖P‖ ≤ r*a*t := v13_center_read_norm_bound hk ha hr hr1 hU hsc hLip x₀ hmode
    hs hs1 A hA₀ hA t ht x w
  have hP' : HasFDerivAt p (ContinuousLinearMap.id ℝ E+(r*t) • P) x :=
    (hasFDerivAt_id x).add (((hA₁ t ht w) x).hasFDerivAt.const_smul (r*t))
  have hDp := hf.hasFDerivAt.comp x hP'
  have hEq : fderiv ℝ (fun y => f q (p y)) x =
      (fderiv ℝ (f q) (p x)).comp (ContinuousLinearMap.id ℝ E+(r*t) • P) := hDp.fderiv
  have hp : ‖(ContinuousLinearMap.id ℝ E+(r*t) • P) g‖ ≤ (1+a*(r*t)^2)*‖g‖ := by
    have hd : ‖P g‖ ≤ (r*a*t)*‖g‖ :=
      (P.le_opNorm g).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
    change ‖g+(r*t) • P g‖ ≤ _
    have he := norm_add_le g ((r*t) • P g)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le ht0)] at he
    calc
      _ ≤ ‖g‖ + r*t*‖P g‖ := he
      _ ≤ ‖g‖ + r*t*(r*a*t*‖g‖) := add_le_add_right (mul_le_mul_of_nonneg_left hd
        (mul_nonneg hr.le ht0)) _
      _ = _ := by ring
  have hqN : ‖fderiv ℝ (f q) (p x)‖ ≤ a := norm_fderiv_le_of_lipschitz ℝ hL
  change ‖r • (fderiv ℝ (fun y => f q (p y)) x) g‖ ≤ _
  rw [hEq,norm_smul,Real.norm_eq_abs,abs_of_pos hr,ContinuousLinearMap.comp_apply]
  calc
    _ ≤ r*(‖fderiv ℝ (f q) (p x)‖*‖(ContinuousLinearMap.id ℝ E+(r*t) • P) g‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ (f q) (p x)).le_opNorm _) hr.le
    _ ≤ r*(a*((1+a*(r*t)^2)*‖g‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hqN hp (norm_nonneg _) ha.le) hr.le
    _ = _ := by ring

end
end ColdStartV13.GainFirstBounds
