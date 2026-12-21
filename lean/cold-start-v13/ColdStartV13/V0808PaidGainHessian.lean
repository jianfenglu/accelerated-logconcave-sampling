import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.VisitArrayConditioning
import ColdStartV13.SmoothGibbsCurvature
import ColdStartV13.FisherHeatPointwise
import ColdStartV13.VisitPositionHessianRoot

/-! Exact physical heat Hessian for the §6.3 gain pairing. The
variance in the relative density is the square of the heat radius. -/
namespace ColdStartV13.V0808PaidGainHessian
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitPositionHessianRoot ColdStartV13.GaussianConvolution
open ColdStartV13.FisherHeatPointwise (logDensity)
open scoped RealInnerProductSpace ContDiff
noncomputable section

variable {d : ℕ}
local notation "X" => Space d

def prior (C : Data d) : Measure X := gibbs (scaledPotential C.U C.a)

instance prior_probability (C : Data d) : IsProbabilityMeasure (prior C) :=
  gibbs_probability (scaled_integrable C.pars.1 (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))

def root (C : Data d) (r : ℝ) (hr : 0<r) (x : X) : X→L[ℝ]X :=
  hessianRoot (smoothedPotential (prior C) r) (smoothedPotential_contDiff (prior C) hr) x

theorem root_geometry (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    Continuous (root C r hr) ∧ (∀ x,‖root C r hr x‖≤Real.sqrt C.a) ∧
      (∀ x u v,⟪root C r hr x u,root C r hr x v⟫_ℝ=-fderiv ℝ (fderiv ℝ (logDensity (prior C) (r^2))) x u v) := by
  let J := smoothedPotential (prior C) r
  have hJ : ContDiff ℝ 2 J := smoothedPotential_contDiff (prior C) hr
  have hQ (x v : X) :
      0≤fderiv ℝ (fderiv ℝ J) x v v ∧ fderiv ℝ (fderiv ℝ J) x v v≤C.a*‖v‖^2 :=
    by
      have h := (v13_normalized_posterior_curvature C.hk C.pars.1 hr hr₁ C.hsc
        (C.hU.differentiable one_ne_zero) C.hlip C.x₀ C.hmode).2.1 x v
      have hκ : 0≤C.κ := zero_le_one.trans C.hk
      have hM : 0≤C.a/(C.κ+C.a) := div_nonneg C.pars.1.le (add_nonneg hκ C.pars.1.le)
      exact ⟨(mul_nonneg hM (sq_nonneg ‖v‖)).trans h.1,h.2⟩
  have hPSD (x v : X) := (hQ x v).1
  have hB (x u v : X) :
      ⟪root C r hr x u,root C r hr x v⟫_ℝ=fderiv ℝ (fderiv ℝ J) x u v := by
    have h := hessianRoot_inner J hJ hPSD x u v
    rw [hessianRoot_adjoint] at h
    exact h
  refine ⟨hessianRoot_continuous J hJ hPSD,?_,?_⟩
  · intro x
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro u
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [←real_inner_self_eq_norm_sq,hB,mul_pow,Real.sq_sqrt C.pars.1.le]
    exact (hQ x u).2
  · intro x u v
    have hJ' : J=-(logDensity (prior C) (r^2)) := by
      funext z
      change smoothedPotential (prior C) r z=-logDensity (prior C) (r^2) z
      unfold smoothedPotential logDensity HeatEquation.density HeatEquation.prefactor
        HeatEquation.normalizer HeatEquation.weight
      simp_rw [norm_sub_rev z]
    have hDer : fderiv ℝ J=-(fderiv ℝ (logDensity (prior C) (r^2))) := by
      rw [hJ']
      funext y
      exact fderiv_neg
    rw [hB,hDer,fderiv_neg]
    rfl

#print axioms root_geometry
#assert_standard_axioms ColdStartV13.V0808PaidGainHessian.root_geometry
end
end ColdStartV13.V0808PaidGainHessian
