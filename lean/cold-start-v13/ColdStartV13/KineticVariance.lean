import ColdStartV13.Lyapunov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Physical parameters and exact smoothing-variance averaging in the v13
discrete Wasserstein current proof. -/
namespace ColdStartV13.KineticVariance
open MeasureTheory Set Filter
open ColdStartV13.Lyapunov
open scoped MeasureTheory Interval

noncomputable section

/-- The actual sampled physical length after multiplying by c. -/
def sampledLength (ell E : ℝ) : ℝ :=
  ell/2*(1+Real.sqrt (E/(1+E)))

theorem sampledLength_bounds {ell E : ℝ} (hell : 0 ≤ ell) (hE : 0 ≤ E) :
    ell/2 ≤ sampledLength ell E ∧ sampledLength ell E ≤ ell := by
  have h1 : 0 < 1+E := by linarith
  have h0 : 0 ≤ E/(1+E) := div_nonneg hE h1.le
  have hE1 : E/(1+E) ≤ 1 := (div_le_iff₀ h1).2 (by linarith)
  have hs : Real.sqrt (E/(1+E)) ≤ 1 := by simpa using Real.sqrt_le_sqrt hE1
  have hp := Real.sqrt_nonneg (E/(1+E))
  unfold sampledLength
  exact ⟨by nlinarith [mul_nonneg hell hp],
    by nlinarith [mul_nonneg hell (sub_nonneg.mpr hs)]⟩

def refresh (ξ : ℝ) : ℝ := (Real.sqrt (1+ξ))⁻¹

theorem refresh_bounds {ξ : ℝ} (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) :
    1/2 ≤ refresh ξ ∧ refresh ξ ≤ 1 ∧ 1-refresh ξ ≤ ξ := by
  have hP : 0 < 1+ξ := by linarith
  have hP1 : 1 ≤ 1+ξ := by linarith
  have hS1 : 1 ≤ Real.sqrt (1+ξ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hP1
  have hs : Real.sqrt (1+ξ) ≤ 1+ξ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hP.le).1
    rw [Real.sq_sqrt hP.le]
    nlinarith [mul_nonneg hξ hP.le]
  have hSpos := Real.sqrt_pos.mpr hP
  have hR : (1+ξ)⁻¹ ≤ refresh ξ := inv_anti₀ hSpos hs
  refine ⟨?_, ?_, ?_⟩
  · exact (show (1:ℝ)/2 ≤ (1+ξ)⁻¹ by
      rw [← one_div]
      exact (div_le_div_iff₀ (by norm_num) hP).2 (by linarith)).trans hR
  · exact inv_le_one_of_one_le₀ hS1
  · have haux : 1-ξ ≤ (1+ξ)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hP).2
      nlinarith [sq_nonneg ξ]
    linarith [haux.trans hR]

theorem physicalWeight_bounds {ξ ell b : ℝ} (hell : 0 < ell)
    (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hb : ell/2 ≤ b ∧ b ≤ ell) :
    (1:ℝ)/4 ≤ refresh ξ*b/ell ∧ refresh ξ*b/ell ≤ 1 := by
  have hr := refresh_bounds hξ hξ₁
  have hb₀ : 0 ≤ b := (half_pos hell).le.trans hb.1
  constructor
  · apply (le_div_iff₀ hell).2
    linarith [mul_le_mul_of_nonneg_right hr.1 hb₀,hb.1]
  · apply (div_le_iff₀ hell).2
    simpa only [one_mul] using (mul_le_of_le_one_left hb₀ hr.2.1).trans hb.2

/-- Physical bounds used in the shifted supporting plane and heat losses. -/
theorem variance_bounds {ξ ell b u : ℝ} (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    (hell : 0 ≤ ell) (hell₁ : ell ≤ 1/32) (hb : ell/2 ≤ b ∧ b ≤ ell)
    (hu : u ≤ ell^2/ξ) :
    ξ*u ≤ 4*b^2 ∧ ξ*(u+b^2) ≤ 2*ell^2 ∧ 2*ξ*(u+b^2) ≤ 1 := by
  have hu' := (le_div_iff₀ hξ).1 hu
  have hb₀ : 0 ≤ b := ((div_nonneg hell (by norm_num : (0:ℝ) ≤ 2))).trans hb.1
  have hs := (sq_le_sq₀ ((div_nonneg hell (by norm_num : (0:ℝ) ≤ 2))) hb₀).2 hb.1
  have hs' := (sq_le_sq₀ hb₀ hell).2 hb.2
  have hξb := mul_le_of_le_one_left (sq_nonneg b) hξ₁
  have hEll := (sq_le_sq₀ hell (by norm_num : (0:ℝ) ≤ 1/32)).2 hell₁
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [hu',hs,hs',hξb,hEll]

/-- Exact application of the physical refresh multiplier to the already
cancelled transport estimate. All transport currents are left explicit. -/
theorem current_pointwise {ξ ell b A h hx L Rz Rb zW bW bP gap vI Q Qout : ℝ}
    (hell : 0 < ell) (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hb : ell/2 ≤ b ∧ b ≤ ell)
    (hhx : 0 ≤ hx) (hA₁ : hx ≤ A) (hA₂ : h ≤ A) (hgap : 0 ≤ gap) (hI : 0 ≤ vI)
    (h₁ : Rb ≤ A-h-zW+Rz) (h₂ : Rz+h/2 ≤ A-L+bW+Rb)
    (hplane : hx-gap-vI ≤ L+(bP-bW))
    (href : zW-bP = ell/b*((refresh ξ)⁻¹*Qout-Q)) :
    Qout-refresh ξ*Q ≤ -hx/8+(A-hx)/2+3*(A-h)/2+gap+vI := by
  let w := refresh ξ*b/ell
  have hw := physicalWeight_bounds hell hξ hξ₁ hb
  have hr : 0 < refresh ξ := (by norm_num : (0:ℝ)<1/2).trans_le (refresh_bounds hξ hξ₁).1
  have hb₀ := (half_pos hell).trans_le hb.1
  have hU := transportCancellation h₁ h₂ hplane
  rw [href] at hU
  have hh := mul_le_mul_of_nonneg_left hU ((by norm_num : (0:ℝ) ≤ 1/4).trans hw.1)
  change w * (ell / b * ((refresh ξ)⁻¹ * Qout - Q)) ≤ _ at hh
  have he : w*(ell/b*((refresh ξ)⁻¹*Qout-Q)) = Qout-refresh ξ*Q := by
    dsimp only [w]
    field_simp [hell.ne',hb₀.ne',hr.ne']
  rw [he] at hh
  have hh' : Qout-refresh ξ*Q ≤ w*(-hx/2+((A-hx)/2+3*(A-h)/2+gap+vI)) := by
    convert hh using 1
    ring
  have hE : 0 ≤ (A-hx)/2+3*(A-h)/2+gap+vI := by linarith
  convert removeWeight hhx hE hw.1 hw.2 hh' using 1
  ring

/-- Normalized average over a nonzero interval, as used for the current. -/
def avg (T : ℝ) (q : ℝ→ℝ) : ℝ := (∫ u in 0..T, q u)/T

private theorem window_integrable {q : ℝ→ℝ} {S C a b : ℝ}
    (hM : Measurable q) (hC : ∀ u ∈ Icc 0 S, |q u| ≤ C)
    (ha : 0 ≤ a) (hb : b ≤ S) (hab : a ≤ b) :
    IntervalIntegrable q volume a b := by
  have h1 : IntervalIntegrable (fun _ : ℝ => C) volume a b := intervalIntegrable_const
  refine h1.mono_fun' hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [uIoc_of_le hab] at hu
  exact hC u ⟨ha.trans hu.1.le,hu.2.trans hb⟩

private theorem window_abs_integral_le {q : ℝ→ℝ} {S C a b : ℝ}
    (hC : ∀ u ∈ Icc 0 S, |q u| ≤ C)
    (ha : 0 ≤ a) (hb : b ≤ S) (hab : a ≤ b) :
    |∫ u in a..b, q u| ≤ (b-a)*C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=q) (a:=a) (b:=b) (C:=C)
      (fun x hx => by
        rw [uIoc_of_le hab] at hx
        exact hC x ⟨ha.trans hx.1.le,hx.2.trans hb⟩)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab),mul_comm C] using h

/-- Shift of a normalized interval average is paid solely by its two
boundary slivers, even without any pointwise regularity beyond measurability. -/
theorem avg_translation {q : ℝ→ℝ} {T δ C : ℝ}
    (hT : 0 < T) (hδ : 0 ≤ δ) (hM : Measurable q)
    (hC : ∀ u ∈ Icc 0 (T+δ), |q u| ≤ C) :
    |avg T (fun u => q (u+δ))-avg T q| ≤ 2*δ/T*C := by
  have hU := window_integrable hM hC (a:=0) (b:=T) le_rfl
    (le_add_of_nonneg_right hδ) hT.le
  have hV := window_integrable hM hC (a:=δ) (b:=T+δ) hδ le_rfl (by linarith)
  have hA := window_integrable hM hC (a:=0) (b:=δ) le_rfl (by linarith) hδ
  have hD := intervalIntegral.integral_interval_sub_interval_comm' hU hV hA
  rw [intervalIntegral.integral_symm T (T+δ),intervalIntegral.integral_symm 0 δ] at hD
  have hD' : (∫ u in δ..T+δ, q u)-(∫ u in 0..T, q u) =
      (∫ u in T..T+δ, q u)-(∫ u in 0..δ, q u) := by linarith [hD]
  unfold avg
  rw [intervalIntegral.integral_comp_add_right,zero_add,← sub_div,hD',abs_div,
    abs_of_pos hT]
  apply (div_le_iff₀ hT).2
  have hTop := window_abs_integral_le hC (a:=T) (b:=T+δ) hT.le le_rfl (by linarith)
  have hBot := window_abs_integral_le hC (a:=0) (b:=δ) le_rfl (by linarith) hδ
  have heq : 2*δ/T*C*T = 2*δ*C := by field_simp [hT.ne']
  rw [heq]
  refine (abs_sub _ _).trans ?_
  linarith only [hTop,hBot,show (T+δ-T)*C=δ*C by ring,show (δ-0)*C=δ*C by ring]

/-- The exact factor three in the v13 Q-shift bound for the physical
interval length ell²/ξ and translation b². -/
theorem physical_avg_shift {q : ℝ→ℝ} {ell ξ b C : ℝ}
    (hell : 0 < ell) (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hb : ell/2 ≤ b ∧ b ≤ ell)
    (hM : Measurable q) (hC : ∀ u ∈ Icc 0 (ell^2/ξ+b^2), |q u| ≤ C) :
    |refresh ξ*avg (ell^2/ξ) (fun u => q (u+b^2))-avg (ell^2/ξ) q| ≤ 3*ξ*C := by
  let T := ell^2/ξ
  have hT : 0 < T := by dsimp [T]; positivity
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0 ⟨le_rfl,by positivity⟩)
  have hr := refresh_bounds hξ.le hξ₁
  have hr₀ : 0 ≤ refresh ξ := (by norm_num : (0:ℝ) ≤ 1/2).trans hr.1
  have hb₀ : 0 ≤ b := (half_pos hell).le.trans hb.1
  have hs := (sq_le_sq₀ hb₀ hell.le).2 hb.2
  have hD : b^2/T ≤ ξ := by
    apply (div_le_iff₀ hT).2
    have heq : ξ*T=ell^2 := by dsimp [T]; field_simp [hξ.ne']
    rw [heq]
    exact hs
  have hAv : |avg T q| ≤ C := by
    unfold avg
    rw [abs_div,abs_of_pos hT]
    apply (div_le_iff₀ hT).2
    simpa [mul_comm T] using
      (window_abs_integral_le hC (a:=0) (b:=T) le_rfl
        (le_add_of_nonneg_right (sq_nonneg b)) hT.le)
  have hDelta := avg_translation hT (sq_nonneg b) hM hC
  let a := avg T q
  let c := avg T (fun u => q (u+b^2))
  change |refresh ξ*c-a| ≤ _
  rw [show refresh ξ*c-a = refresh ξ*(c-a)+(refresh ξ-1)*a by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr₀,abs_of_nonpos (sub_nonpos.mpr hr.2.1)]
  have h1 := mul_le_mul_of_nonneg_left hDelta hr₀
  have h2 := mul_le_mul_of_nonneg_left hAv (sub_nonneg.mpr hr.2.1)
  have h3 : 2*b^2/T*C ≤ 2*ξ*C := by
    rw [mul_div_assoc]
    gcongr
  have h4 := mul_le_of_le_one_left (show 0 ≤ 2*b^2/T*C by positivity) hr.2.1
  have h5 := mul_le_mul_of_nonneg_right hr.2.2 hC₀
  change refresh ξ * |c-a| + -(refresh ξ - 1)*|a| ≤ _
  linarith only [h1,h2,h3,h4,h5]

end
end ColdStartV13.KineticVariance
