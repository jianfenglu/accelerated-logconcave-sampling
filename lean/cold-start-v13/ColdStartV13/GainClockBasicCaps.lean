import ColdStartV13.GainFirstBounds

/-! Explicit zeroth/first physical clock input sizes under the actual
axis flow: a Gronwall price for the scalar inverse and the sharp
center sensitivity in its product. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Topology
namespace ColdStartV13.GainClockBasicCaps

noncomputable section
open ColdStartV13.GainFirstBounds ColdStartV13.GainActualForwardClock
open ColdStartV13.GainSkewScalar ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open private reverseTime reverseTime_mem reverse_trajectory trajectories_gronwall
  from ColdStartV13.GainGlobal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option maxHeartbeats 1000000 in
/-- Actual op norm of the skew variation and the derivative of a
horizontal-prefix force. No unproved higher derivative bounds are used. -/
theorem v13_axis_clock_basic_caps {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (x : E) (A : E×E→ℝ→E)
    (hA : ∀ p, A p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (A p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (A p t))
      (Icc 0 s) t) (φ : E≃E) (hφ : ∀ w, φ w = A (x,w) s) :
    let F := scaledPotential U a
    let μ := gibbs F
    let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) s) x))
    let Q := fun (t : ℝ) (w : E) => axisForce μ F r x t (A (x,w) t)
    (∀ w, ‖M w‖ ≤ Real.exp (a*r^2*s)*(r*a*s)) ∧
      ∀ t ∈ Icc 0 s, ∀ w, ‖fderiv ℝ (Q t) w‖ ≤ Real.exp (a*r^2*t)*(r*a*t) := by
  intro F μ M Q
  let p := fun t : ℝ => r*Real.sqrt (1-t^2)
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  let K : ℝ≥0 := ⟨a*r^2,by positivity⟩
  let f := meanForce μ F
  let v := fun (t : ℝ) (z : E) => -r • axisForce μ F r x t z
  have hp (t : ℝ) (ht : t ∈ Icc 0 s) : 0 < p t ∧ p t ≤ 1 := by
    have hminus : 0 < 1-t := sub_pos.mpr (ht.2.trans_lt hs1)
    have hplus : 0 < 1+t := by linarith [ht.1]
    have hn : 0 < 1-t^2 := by nlinarith [mul_pos hminus hplus]
    exact ⟨mul_pos hr (Real.sqrt_pos.mpr hn),
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by nlinarith : 1-t^2 ≤ 1)) hr.le).trans_eq
        (mul_one _)).trans hr1⟩
  have hf (t : ℝ) (ht : t ∈ Icc 0 s) : LipschitzWith a₀ (f (p t)) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode _ (hp t ht).1 (hp t ht).2
  have hAxis (t : ℝ) (ht : t ∈ Icc 0 s) :
      LipschitzWith ⟨a*(r*t),mul_nonneg ha.le (mul_nonneg hr.le ht.1)⟩ (axisForce μ F r x t) := by
    apply LipschitzWith.of_dist_le_mul
    intro w z
    have H := (hf t ht).dist_le_mul (x+(r*t) • w) (x+(r*t) • z)
    simp only [dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hr.le ht.1)] at H ⊢
    change ‖f (p t) (x+(r*t) • w)-f (p t) (x+(r*t) • z)‖ ≤ a*(r*t)*‖w-z‖
    change ‖f (p t) (x+(r*t) • w)-f (p t) (x+(r*t) • z)‖ ≤ a*(r*t*‖w-z‖) at H
    simpa only [mul_assoc] using H
  have hVel (t : ℝ) (ht : t ∈ Icc 0 s) : LipschitzWith K (v t) := by
    apply LipschitzWith.of_dist_le_mul
    intro w z
    have H := (hAxis t ht).dist_le_mul w z
    rw [dist_eq_norm,dist_eq_norm] at H ⊢
    change ‖-r • axisForce μ F r x t w - -r • axisForce μ F r x t z‖ ≤ a*r^2*‖w-z‖
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left H hr.le).trans ?_
    change r*(a*(r*t)*‖w-z‖) ≤ a*r^2*‖w-z‖
    calc
      _ = (a*r^2*‖w-z‖)*t := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((ht.2.trans hs1.le))
  have hFwd (t : ℝ) (ht : t ∈ Icc 0 s) :
      LipschitzWith ⟨Real.exp (a*r^2*t),(Real.exp_pos _).le⟩ (fun w => A (x,w) t) := by
    apply LipschitzWith.of_dist_le_mul
    intro w z
    have H := trajectories_gronwall hVel ((hA (x,w)).2) ((hA (x,z)).2) t ht
    rw [(hA (x,w)).1,(hA (x,z)).1,sub_zero,mul_comm] at H
    exact H
  let rev := reverseTime 0 s
  let vR := fun t z => -v (rev t) z
  have hVR (t : ℝ) (ht : t ∈ Icc 0 s) : LipschitzWith K (vR t) := by
    apply LipschitzWith.of_dist_le_mul
    intro w z
    change dist (-v (rev t) w) (-v (rev t) z) ≤ _
    rw [dist_neg_neg]
    exact (hVel _ (reverseTime_mem ht)).dist_le_mul w z
  have hInv : LipschitzWith ⟨Real.exp (a*r^2*s),(Real.exp_pos _).le⟩ φ.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro w z
    have hβ (g : E) (t : ℝ) (ht : t ∈ Icc 0 s) :
        HasDerivWithinAt (A (x,φ.symm g) ∘ rev) (vR t ((A (x,φ.symm g) ∘ rev) t)) (Icc 0 s) t :=
      reverse_trajectory v (A (x,φ.symm g)) ((hA (x,φ.symm g)).2) t ht
    have HB := trajectories_gronwall hVR (hβ w) (hβ z) s (right_mem_Icc.mpr hs.le)
    have hR0 : rev 0 = s := by simp [rev,reverseTime]
    have hRs : rev s = 0 := by simp [rev,reverseTime]
    simp only [Function.comp_apply,hR0,hRs,(hA (x,φ.symm w)).1,(hA (x,φ.symm z)).1,
      ← hφ,Equiv.apply_symm_apply,sub_zero] at HB
    change dist (φ.symm w) (φ.symm z) ≤ dist w z * Real.exp (a*r^2*s) at HB
    change dist (φ.symm w) (φ.symm z) ≤ Real.exp (a*r^2*s) * dist w z
    simpa only [mul_comm (dist w z)] using HB
  refine ⟨fun w => ?_,fun t ht w => ?_⟩
  · have hx := v13_center_read_norm_bound hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
        (fun t x w => A (x,w) t) (fun x w => (hA (x,w)).1) (fun t ht y v => (hA (y,v)).2 t ht)
        s (right_mem_Icc.mpr hs.le) x w
    unfold M
    rw [norm_neg]
    exact ((fderiv ℝ φ.symm (φ w)).opNorm_comp_le _).trans
      (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hInv) hx (norm_nonneg _) (Real.exp_pos _).le)
  · have hQ := (hAxis t ht).comp (hFwd t ht)
    have h := norm_fderiv_le_of_lipschitz ℝ hQ (x₀:=w)
    change ‖fderiv ℝ (Q t) w‖ ≤ (a*(r*t))*Real.exp (a*r^2*t) at h
    convert h using 1
    ring

end
end ColdStartV13.GainClockBasicCaps
