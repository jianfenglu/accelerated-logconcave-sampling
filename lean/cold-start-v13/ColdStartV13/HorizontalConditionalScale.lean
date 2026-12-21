import ColdStartV13.VisitShift

/-! Normalization of the true horizontal leg after the fixed angular
leg. The estimates use the manuscript's graded radius, all signs of
θ, and include t=0. This proves only geometry, not the force jet. -/
namespace ColdStartV13.HorizontalConditionalScale
open ColdStartV13.VisitShift
noncomputable section

set_option maxHeartbeats 300000 in
theorem conditioned_horizontal_scale {R L t θ r : ℝ} (g : Geometry R L t θ) :
    let c := Real.sqrt (1-θ^2)
    let b := t/c
    let ρ := Real.sqrt (1-b^2)
    0<c ∧ c≤1 ∧ 0≤b ∧ b<1 ∧ 0<ρ ∧ c*ρ=radial t θ ∧
    (r*c)*b=r*t ∧ (r*c)*ρ=r*radial t θ ∧
    1-t≤2*(radial t θ)^2 ∧
    (∀ {ω J : ℝ}, 0≤J → |ω|≤J*(1-t) → |ω/c|/ρ^2≤2*J) := by
  intro c b ρ
  have hR := g.ratio_pos
  have ht := g.time_lo
  have ht1 : t≤1 := g.time_hi.trans g.endpoint_bounds.2.1
  have hv : t^2≤1-R^2 := by
    have hh := pow_le_pow_left₀ g.time_lo g.time_hi 2
    rwa [g.endpoint_bounds.2.2] at hh
  have hθ : θ^2≤R^2/2 := g.angle_sq.trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by nlinarith [g.precision]))
  have hU : 0<1-t^2-θ^2 := by nlinarith [sq_pos_of_pos hR]
  have hc2 : 0<1-θ^2 := by nlinarith [sq_nonneg t]
  have hc := Real.sqrt_pos.mpr hc2
  have hc1 : c≤1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg θ])
  have hcsq : c^2=1-θ^2 := Real.sq_sqrt hc2.le
  have hbc : c*b=t := by
    change c*(t/c)=t
    rw [← mul_div_assoc,mul_comm c t,mul_div_cancel_right₀ _ hc.ne']
  have hb0 : 0≤b := div_nonneg ht hc.le
  have hb1 : b<1 := by
    apply (div_lt_iff₀ hc).2
    rw [one_mul]
    refine (sq_lt_sq₀ ht hc.le).mp ?_
    nlinarith only [hcsq,hU]
  have hρ0 : 0<1-b^2 := by
    nlinarith [mul_pos (sub_pos.mpr hb1) (show 0<b+1 by linarith)]
  have hp := Real.sqrt_pos.mpr hρ0
  have hpsq : ρ^2=1-b^2 := Real.sq_sqrt hρ0.le
  have he : c*ρ=radial t θ := by
    apply (sq_eq_sq₀ (a:=c*ρ) (b:=radial t θ) (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,hpsq, g.radial_bounds.1, mul_sub, mul_one, ← mul_pow,hbc,hcsq]
    ring
  have hrel : 1-t≤2*(radial t θ)^2 := by
    rw [g.radial_bounds.1]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  refine ⟨hc,hc1,hb0,hb1,hp,he,?_,?_,hrel,?_⟩
  · rw [mul_assoc,hbc]
  · rw [mul_assoc,he]
  · intro w J hJ hw
    have hpr : 0<ρ^2 := by positivity
    have hh : (radial t θ)^2=c^2*ρ^2 := by rw [← he,mul_pow]
    rw [abs_div,abs_of_pos hc,div_div]
    apply (div_le_iff₀ (mul_pos hc hpr)).2
    calc
      _ ≤ J*(1-t) := hw
      _ ≤ J*(2*(radial t θ)^2) := mul_le_mul_of_nonneg_left hrel hJ
      _ = c*((2*J)*(c*ρ^2)) := by rw [hh]; ring
      _ ≤ 1*((2*J)*(c*ρ^2)) := mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = _ := by ring

end
end ColdStartV13.HorizontalConditionalScale

#print axioms ColdStartV13.HorizontalConditionalScale.conditioned_horizontal_scale
