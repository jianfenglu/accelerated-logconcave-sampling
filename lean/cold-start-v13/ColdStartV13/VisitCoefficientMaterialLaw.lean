import ColdStartV13.VisitCoefficientArrayCurvature
import ColdStartV13.ClockWeightedDivergence
/-! The moving array potential satisfies the continuity equation at the
manuscript's velocity dot m z. The vector field has zero ambient divergence;
the material variation of the absolute log density also vanishes. -/
namespace ColdStartV13.VisitCoefficientMaterialLaw
open MeasureTheory ProbabilityTheory Filter Finset Real InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.RetainedWarmLikelihood
open scoped Topology
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

private def block (y : Y) (j : Fin m) : X := WithLp.toLp 2 (fun i => y (j,i))

theorem read_sum (e : Fin m→ℝ) (y : Y) : (lift e).adjoint y = ∑ j, e j • block y j := by
  ext i
  rw [adjoint_apply_coord]
  simp [block]

theorem moving_read {e : ℝ→Fin m→ℝ} (h : Fin m→ℝ) {t β : ℝ}
    (he : ∀ i, HasDerivAt (fun s => e s i) (h i) t) (y : Y) :
    HasDerivAt (fun s => normalizedRead β (e s) y) (β⁻¹ • (lift h).adjoint y) t := by
  change HasDerivAt (fun s => β⁻¹ • (lift (e s)).adjoint y) _ _
  simp_rw [read_sum]
  have hd : HasDerivAt (fun s => ∑ i, e s i • block y i) (∑ i, h i • block y i) t :=
    HasDerivAt.fun_sum (u:=univ) (fun i _ => (he i).smul_const (block y i))
  exact hd.const_smul (β⁻¹ : ℝ)

def velocity (μ : Measure X) (β : ℝ) (e h : Fin m→ℝ) (y : Y) : Y :=
  lift h (z μ β (normalizedRead β e y))

theorem velocity_divergence_zero (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ}
    (hβ : β^2<1) (e h : Fin m→ℝ) (ho : (∑ i, e i*h i)=0) (y : Y) :
    ColdStartV13.ClockWeightedDivergence.divergence (velocity μ β e h) y = 0 := by
  let K := Q μ β (normalizedRead β e y)
  let A := (lift (d:=d) h).toLinearMap
  let B := (lift (d:=d) e).adjoint.toLinearMap
  have heq : (fderiv ℝ (velocity μ β e h) y).toLinearMap =
      ((A.comp K.toLinearMap).comp B) := by
    apply LinearMap.ext
    intro v
    exact velocity_spatial_derivative μ hβ e h y v
  have hzero : B.comp A=0 := by
    apply LinearMap.ext
    intro v
    exact orthogonal_lift e h ho v
  unfold ColdStartV13.ClockWeightedDivergence.divergence
  rw [heq,LinearMap.trace_comp_cycle', hzero,LinearMap.zero_comp,map_zero]

theorem potential_time (μ : Measure X) [IsProbabilityMeasure μ] {β t : ℝ}
    (hβ : β^2<1) (e : ℝ→Fin m→ℝ) (h : Fin m→ℝ)
    (he : ∀ i, HasDerivAt (fun s => e s i) (h i) t) (y : Y) :
    HasDerivAt (fun s => arrayV μ β (e s) y) (-inner ℝ (velocity μ β (e t) h y) y) t := by
  let Y₀ := normalizedRead β (e t) y
  let w := velocity μ β (e t) h y
  have hh := (((ell_contDiff μ hβ).differentiable (by norm_num) Y₀).hasFDerivAt.comp_hasDerivAt
    t (moving_read h he y))
  have ht : HasDerivAt (fun s => ell μ β (normalizedRead β (e s) y))
      (inner ℝ w y) t := by
    convert hh using 1
    · rfl
    rw [show inner ℝ w y = inner ℝ (z μ β Y₀) ((lift h).adjoint y) from
      ((lift h).adjoint_inner_right _ y).symm,z_test]
    simp only [map_smul,smul_eq_mul,div_eq_mul_inv]
    ring
  simp_rw [actual_log_density μ hβ]
  exact (ht.const_sub (quad y)).sub_const _

theorem potential_space (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ}
    (hβ : β^2<1) (e h : Fin m→ℝ) (ho : (∑ i,e i*h i)=0) (y : Y) :
    fderiv ℝ (arrayV μ β e) y (velocity μ β e h y) =
      inner ℝ (velocity μ β e h y) y := by
  let w := velocity μ β e h y
  let R := normalizedRead (d:=d) β e
  have hz : R w=0 := by
    change β⁻¹ • (lift e).adjoint (lift h _) = 0
    rw [orthogonal_lift e h ho,smul_zero]
  have hR := ((ell_contDiff μ hβ).differentiable (by norm_num) (R y)).hasFDerivAt.comp y R.hasFDerivAt
  have hQ : HasFDerivAt quad (innerSL ℝ y) y := by
    have h := (hasFDerivAt_id y).norm_sq.const_mul (1/2:ℝ)
    convert h using 1
    · funext x;change ‖x‖^2/2 = 1/2*‖x‖^2;ring
    · ext v; simp only [smul_apply,smul_eq_mul,id_eq,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply,innerSL_apply_apply];ring
  have hW : arrayV μ β e =
      fun x : Y => quad x-ell μ β (R x)-log (ColdStartV13.HeatEquation.prefactor X 1) :=
    funext (actual_log_density μ hβ e)
  have hd := ((hQ.sub hR).sub_const (log (ColdStartV13.HeatEquation.prefactor X 1))).fderiv
  change fderiv ℝ (arrayV μ β e) y w = _
  rw [hW, show fderiv ℝ (fun x : Y => quad x-ell μ β (R x)-log (ColdStartV13.HeatEquation.prefactor X 1)) y = _ from hd]
  change inner ℝ y w - fderiv ℝ (ell μ β) (R y) (R w) = inner ℝ w y
  rw [hz,map_zero,sub_zero,real_inner_comm]

/-- Pointwise continuity equation for the actual source potential and
actual velocity, with no continuity-equation or transport premise. -/
theorem actual_continuity (μ : Measure X) [IsProbabilityMeasure μ] {β t : ℝ}
    (hβ : β^2<1) (e : ℝ→Fin m→ℝ) (h : Fin m→ℝ)
    (he : ∀ i, HasDerivAt (fun s => e s i) (h i) t)
    (hn : ∀ᶠ s in 𝓝 t, (∑ i,e s i^2)=β^2) (y : Y) :
    let w := velocity μ β (e t) h
    deriv (fun s => arrayV μ β (e s) y) t + fderiv ℝ (arrayV μ β (e t)) y (w y) =
      ColdStartV13.ClockWeightedDivergence.divergence w y := by
  intro w
  have ho := m_perp_dot h he hn
  rw [(potential_time μ hβ e h he y).deriv,potential_space μ hβ (e t) h ho,
    velocity_divergence_zero μ hβ (e t) h ho]
  abel
end
end ColdStartV13.VisitCoefficientMaterialLaw
#print axioms ColdStartV13.VisitCoefficientMaterialLaw.velocity_divergence_zero
#print axioms ColdStartV13.VisitCoefficientMaterialLaw.actual_continuity
