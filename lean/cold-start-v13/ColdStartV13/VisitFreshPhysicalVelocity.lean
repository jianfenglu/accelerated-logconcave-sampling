import ColdStartV13.VisitFreshSkewOrbit
import ColdStartV13.GainActualForwardClock
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace ColdStartV13.VisitFreshPhysicalVelocity
open ColdStartV13.GainActualForwardClock ColdStartV13.GainSkewScalar
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
noncomputable section
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem two_prices (γ : Measure Ω) (R D dD : Ω→E) (hR : AEStronglyMeasurable R γ)
    (M : ℝ) (h : ∀ w,‖R w‖≤M*‖D w‖+‖dD w‖) (hD : MemLp D 2 γ) (hd : MemLp dD 2 γ) :
    MemLp R 2 γ ∧ (∫ z, ‖R z‖^2 ∂γ)≤2*M^2*(∫ z,‖D z‖^2 ∂γ)+2*(∫ z,‖dD z‖^2 ∂γ) := by
  have hi1 := hD.integrable_norm_pow (by norm_num)
  have hi2 := hd.integrable_norm_pow (by norm_num)
  have hi : Integrable (fun z=>2*M^2*‖D z‖^2+2*‖dD z‖^2) γ := (hi1.const_mul _).add (hi2.const_mul _)
  have hp (z) : ‖R z‖^2≤2*M^2*‖D z‖^2+2*‖dD z‖^2 := by
    have hx := pow_le_pow_left₀ (norm_nonneg _) (h z) 2
    nlinarith only [hx,sq_nonneg (M*‖D z‖-‖dD z‖)]
  have hiR : Integrable (fun z=>‖R z‖^2) γ := hi.mono' (hR.norm.pow 2) (by
    filter_upwards with z
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hp z)
  refine ⟨(memLp_two_iff_integrable_sq_norm hR).2 hiR,?_⟩
  have he := integral_mono hiR hi hp
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _),integral_const_mul,integral_const_mul] at he
  exact he

theorem axis_lip {U : E→ℝ} {κ a r t : ℝ} (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (ht : 0≤t) (ht1 : t<1) (x : E) :
    let F := scaledPotential U a
    LipschitzWith (⟨a,ha.le⟩:ℝ≥0) (axisForce (gibbs F) F r x t) := by
  intro F
  have hq : 0<sqrt (1-t^2) := Real.sqrt_pos.2 (by nlinarith only [mul_pos (sub_pos.mpr ht1) (by linarith : 0<1+t)])
  have hq1 : sqrt (1-t^2)≤1 := (sqrt_le_iff).2 ⟨zero_le_one,by nlinarith only [sq_nonneg t]⟩
  have h := actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode _ (mul_pos hr hq)
    ((mul_le_mul hr1 hq1 hq.le zero_le_one).trans_eq (one_mul _))
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm]
  have he := h.norm_sub_le (x+(r*t) • u) (x+(r*t) • v)
  rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_of_nonneg (mul_nonneg hr.le ht)] at he
  have hrt := (mul_le_mul hr1 ht1.le ht zero_le_one).trans_eq (one_mul _)
  exact he.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hrt) ha.le)

/-- The literal initial Δ = dot B + F'(B), controlled by same-Gaussian-tape
B-A and dot B-dot A for the genuine scalar ODE. -/
theorem initial {U : E→ℝ} {κ a t : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (ht : 0≤t) (ht1 : t<1) (x : E) (B A dB : E→E) (hB : Measurable B) (hdB : Measurable dB) :
    let γ := stdGaussian E
    let F := scaledPotential U a
    let f := axisForce (gibbs F) F 1 x t
    let D := fun z=>B z-A z
    let dD := fun z=>dB z-(-f (A z))
    let Δ := fun z=>dB z+f (B z)
    MemLp D 2 γ → MemLp dD 2 γ → MemLp Δ 2 γ ∧
    (∫ z,‖Δ z‖^2 ∂γ)≤2*a^2*(∫ z, ‖D z‖^2 ∂γ)+2*(∫ z,‖dD z‖^2 ∂γ) := by
  intro γ F f D dD Δ hD hdD
  have hf := axis_lip hk ha (r:=1) zero_lt_one le_rfl hU hsc hLip x₀ hmode ht ht1 x
  apply two_prices γ Δ D dD (hdB.add (hf.continuous.measurable.comp hB)).aestronglyMeasurable a _ hD hdD
  intro z
  have he : Δ z=(f (B z)-f (A z))+dD z := by dsimp [Δ,dD];abel
  rw [he]; exact (norm_add_le _ _).trans (add_le_add_left (hf.norm_sub_le (B z) (A z)) _)

/-- The literal Rloc on the comparison tree (speed c on both paths).
Here C is the same skew-clock scalar comparator φ((Ψ z).1); no force
or derivative discrepancy at different independent tapes is used. -/
theorem local_residual {U : E→ℝ} {κ a r s c : ℝ} (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (hs : 0≤s) (hs1 : s<1) (hc : 0≤c) (x : E) (Cfit C dG : E×E→E)
    (hCfit : Measurable Cfit) (hdG : Measurable dG) :
    let γ := (stdGaussian E).prod (stdGaussian E)
    let F := scaledPotential U a
    let f := axisForce (gibbs F) F r x s
    let Q := meanForce (gibbs F) F r x
    let D := fun z=>Cfit z-C z
    let dD := fun z=>dG z-c • (Q-f (C z))
    let R := fun z=>c • (Q-f (Cfit z))-dG z
    MemLp D 2 γ → MemLp dD 2 γ → MemLp R 2 γ ∧
    (∫ z,‖R z‖^2 ∂γ)≤2*(c*a)^2*(∫ z, ‖D z‖^2 ∂γ)+2*(∫ z,‖dD z‖^2 ∂γ) := by
  intro γ F f Q D dD R hD hdD
  have hf := axis_lip hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x
  have hm : Measurable R := ((measurable_const.sub (hf.continuous.measurable.comp hCfit)).const_smul c).sub hdG
  apply two_prices γ R D dD hm.aestronglyMeasurable (c*a) _ hD hdD
  intro z
  have he : R z= -(c • (f (Cfit z)-f (C z)))-dD z := by dsimp [R,dD];simp only [smul_sub];abel
  rw [he]
  have hh := norm_sub_le (-(c • (f (Cfit z)-f (C z)))) (dD z)
  rw [norm_neg,norm_smul,Real.norm_of_nonneg hc] at hh
  exact hh.trans (add_le_add_left ((mul_le_mul_of_nonneg_left (hf.norm_sub_le (Cfit z) (C z)) hc).trans_eq
    (by change c*(a*‖Cfit z-C z‖)=(c*a)*‖D z‖;dsimp [D];ring)) _)
#print axioms axis_lip
#print axioms initial
#print axioms local_residual
end
end ColdStartV13.VisitFreshPhysicalVelocity
