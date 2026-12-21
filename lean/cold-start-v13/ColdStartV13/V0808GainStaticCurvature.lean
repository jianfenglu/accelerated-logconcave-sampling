import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808PaidGainHessian
import ColdStartV13.VisitNativeTranslatedReference

/-! The fixed-side high reference takes a variance, while the physical
table is indexed by its standard-deviation radius. This is precisely the
translation and normalization needed by the same-law static high cost. -/
namespace ColdStartV13.V0808GainStaticCurvature
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitPositionHessianRoot
open ColdStartV13.V0808PaidGainHessian (prior root)
open scoped RealInnerProductSpace ContDiff
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d

def potential (C : Data d) (r : ℝ) (D : ArraySpace n d→L[ℝ]X)
    (a : ArraySpace n d) (x : X) : ℝ :=
  -Real.log (ColdStartV13.HeatEquation.density (prior C) (r^2) (x+D a))

theorem translated (C : Data d) (r : ℝ) (D : ArraySpace n d→L[ℝ]X) (a : ArraySpace n d) :
    potential C r D a = fun x=>smoothedPotential (prior C) r (x+D a) := by
  funext x
  unfold potential smoothedPotential HeatEquation.density HeatEquation.prefactor
    HeatEquation.normalizer HeatEquation.weight
  simp_rw [norm_sub_rev (x+D a)]

theorem potential_C2 (C : Data d) {r : ℝ} (hr : 0<r) (D : ArraySpace n d→L[ℝ]X)
    (a : ArraySpace n d) : ContDiff ℝ 2 (potential C r D a) := by
  rw [translated]
  exact (smoothedPotential_contDiff (prior C) hr).comp (contDiff_id.add contDiff_const)

theorem potential_hessian (C : Data d) (r : ℝ) (D : ArraySpace n d→L[ℝ]X)
    (a : ArraySpace n d) (x u v : X) :
    fderiv ℝ (fderiv ℝ (potential C r D a)) x u v =
      fderiv ℝ (fderiv ℝ (smoothedPotential (prior C) r)) (x+D a) u v := by
  rw [translated]
  have he : fderiv ℝ (fun x=>smoothedPotential (prior C) r (x+D a)) =
      fun x=>fderiv ℝ (smoothedPotential (prior C) r) (x+D a) :=
    funext (fun _=>fderiv_comp_add_right _)
  rw [he,fderiv_comp_add_right]

theorem potential_psd (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (D : ArraySpace n d→L[ℝ]X) (a : ArraySpace n d) (x z : X) :
    0≤fderiv ℝ (fderiv ℝ (potential C r D a)) x z z := by
  rw [potential_hessian]
  have h := (v13_normalized_posterior_curvature C.hk C.pars.1 hr hr₁ C.hsc
    (C.hU.differentiable one_ne_zero) C.hlip C.x₀ C.hmode).2.1 (x+D a) z
  exact (mul_nonneg (div_nonneg C.pars.1.le
    (add_nonneg (zero_le_one.trans C.hk) C.pars.1.le)) (sq_nonneg ‖z‖)).trans h.1

/-- Pointwise origin of the static quadratic term of the high score.
This is the precise heat radius used by the native static table. -/
theorem squared (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (D : ArraySpace n d→L[ℝ]X) (a : ArraySpace n d) (x z : X) :
    ‖hessianRoot (potential C r D a) (potential_C2 C hr D a) x z‖^2 =
      ‖root C r hr (x+D a) z‖^2 := by
  have hs := hessianRoot_inner _ (potential_C2 C hr D a) (potential_psd C hr hr₁ D a) x z z
  rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq,potential_hessian] at hs
  have ht := (V0808PaidGainHessian.root_geometry C hr hr₁).2.2 (x+D a) z z
  rw [real_inner_self_eq_norm_sq] at ht
  have heQ : smoothedPotential (prior C) r = -(ColdStartV13.FisherHeatPointwise.logDensity (prior C) (r^2)) := by
    funext x
    have e := congrFun (translated C r (0 : ArraySpace n d→L[ℝ]X) a) x
    simpa only [potential,zero_apply,add_zero,ColdStartV13.FisherHeatPointwise.logDensity,
      Pi.neg_apply] using e.symm
  let f := ColdStartV13.FisherHeatPointwise.logDensity (prior C) (r^2)
  have hf : fderiv ℝ (-f) = -(fderiv ℝ f) := by
    funext y
    simp only [fderiv_neg,Pi.neg_apply]
  rw [heQ] at hs
  change ‖hessianRoot (potential C r D a) (potential_C2 C hr D a) x z‖^2 =
    fderiv ℝ (fderiv ℝ (-f)) (x+D a) z z at hs
  rw [hf] at hs
  simp only [fderiv_neg,neg_apply] at hs
  exact hs.trans ht.symm

/-- The same mark appearing in the upper physical fibre has only a
contractive spare normalization; the static price is not replaced. -/
theorem scaled_le (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (D : ArraySpace n d→L[ℝ]X) (a b : ArraySpace n d) (hDa : D a=D b)
    (x z : X) (ρ : ℝ) (hρ : ρ^2≤1) :
    ‖hessianRoot (potential C r D a) (potential_C2 C hr D a) x (ρ • z)‖^2 ≤
      ‖root C r hr (x+D b) z‖^2 := by
  rw [squared C hr hr₁, hDa,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) hρ

end
end ColdStartV13.V0808GainStaticCurvature

#assert_standard_axioms ColdStartV13.V0808GainStaticCurvature.squared
#assert_standard_axioms ColdStartV13.V0808GainStaticCurvature.scaled_le
#print axioms ColdStartV13.V0808GainStaticCurvature.squared
#print axioms ColdStartV13.V0808GainStaticCurvature.scaled_le
