import ColdStartV13.VisitPosteriorGrowth
import ColdStartV13.VisitCoefficientPhysicalCube
import ColdStartV13.ComparisonPosteriorForce
import ColdStartV13.VisitGaussianZeroMismatch

open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
namespace ColdStartV13.VisitGaussianPhysicalLeafPrice
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GaussianConvolution ColdStartV13.ImplicitRowMap
open ColdStartV13.VisitGaussianInitialMismatch (rms)
open MeasureTheory Set
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

private def aNN (C : Data d) : NNReal := ⟨C.a,C.pars.1.le⟩

theorem grad_lip (C : Data d) :
    LipschitzWith (aNN C) (gradient (scaledPotential C.U C.a)) :=
  ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient C.hU.differentiable_one C.hlip (aNN C)

set_option maxHeartbeats 360000 in
/-- Original §5 terminal posterior-to-point-force price at a single
executed/comparison leaf pair. The mode condition is the original
normalized moderate target, not any supplementary approximation. -/
theorem pointwise_both (C : Data d) (hmode₀ : ∀ y,C.U 0≤C.U y)
    {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (y x : E) :
    ‖C.frame.force r x‖≤2*C.a*(‖x‖+Real.sqrt (d:ℝ)) ∧
    ‖gradient (scaledPotential C.U C.a) y-C.frame.force r x‖ ≤
      C.a*‖y-x‖+C.a*r*(‖x‖+2*Real.sqrt (d:ℝ)) := by
  let F := scaledPotential C.U C.a
  let a := aNN C
  have hκ : 0<C.κ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le C.hk)
  have ha : (a:ℝ)=C.a := rfl
  have hF : ContDiff ℝ 1 F :=
    C.hU.comp (show ContDiff ℝ 1 (fun z:E=>Real.sqrt C.a • z) by fun_prop)
  have hFS : StrongConvexOn univ (C.a*C.κ⁻¹) F :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn C.pars.1.le C.hsc
  have hL : LipschitzWith a (gradient F) := grad_lip C
  have h0 : ∀z,F 0≤F z := by
    intro z
    simpa only [F,scaledPotential,smul_zero] using hmode₀ (Real.sqrt C.a • z)
  have hg := (VisitPosteriorGrowth.posterior_force_growth hF.differentiable_one
    (show a≤1 by exact_mod_cast C.pars.2.1) (mul_pos C.pars.1 hκ) hr hr₁ hFS h0 hL x)
  have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode hκ C.hsc C.hU.continuous C.x₀ C.hmode)
  have hX : C.frame.force r x=VisitPosteriorGrowth.posteriorForce F r x := by
    rw [VisitCoefficientPhysicalCube.native_force,meanForce_eq_gradient_smoothed hF hL hZ hr]
    unfold VisitPosteriorGrowth.posteriorForce
    apply congrArg (fun J : E→ℝ=>gradient J x)
    funext y
    simp only [ColdStartV13.HeatEquation.density,ColdStartV13.HeatEquation.prefactor,
      ColdStartV13.HeatEquation.normalizer,ColdStartV13.HeatEquation.weight,
      smoothedPotential,norm_sub_rev y]
  rw [hX]
  have hTri := dist_triangle (gradient F y) (gradient F x) (VisitPosteriorGrowth.posteriorForce F r x)
  simp only [dist_eq_norm] at hTri
  have hA := hL.norm_sub_le y x
  refine ⟨?_,hTri.trans (add_le_add hA ?_)⟩
  · simpa only [finrank_euclideanSpace_fin,ha] using hg.1
  · rw [norm_sub_rev]
    simpa only [finrank_euclideanSpace_fin,ha] using hg.2

theorem pointwise (C : Data d) (hmode₀ : ∀ y,C.U 0≤C.U y)
    {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (y x : E) :
    ‖gradient (scaledPotential C.U C.a) y-C.frame.force r x‖ ≤
      C.a*‖y-x‖+C.a*r*(‖x‖+2*Real.sqrt (d:ℝ)) :=
  (pointwise_both C hmode₀ hr hr₁ y x).2

/-- Actual stored fitted force growth, uniform for every original
native row, including rows reached through references. -/
theorem force_rms {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Data d) (hmode₀ : ∀ y,C.U 0≤C.U y) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (x : Ω→E) (hx : MemLp x 2 μ) :
    let Q := fun z=>C.frame.force r (x z)
    MemLp Q 2 μ ∧ rms μ Q≤2*C.a*(rms μ x+Real.sqrt (d:ℝ)) := by
  intro Q
  let c := Real.sqrt (d:ℝ)
  let g := fun z : Ω=>2*C.a*(‖x z‖+c)
  have hg : MemLp g 2 μ := (hx.norm.add (memLp_const _)).const_mul _
  have hQ : AEStronglyMeasurable Q μ :=
    (C.frame.force_lip hr hr₁).continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable
  have hgQ z : ‖Q z‖≤g z := (pointwise_both C hmode₀ hr hr₁ (x z) (x z)).1
  have hQL : MemLp Q 2 μ := hg.mono' hQ (ae_of_all _ hgQ)
  refine ⟨hQL,(lpNorm_mono_real hg hgQ).trans ?_⟩
  have ha : 0≤2*C.a := mul_nonneg (by norm_num) C.pars.1.le
  change lpNorm ((2*C.a) • (fun z=>‖x z‖+c)) 2 μ≤_
  rw [lpNorm_const_smul]
  change ‖2*C.a‖ * lpNorm (fun z=>‖x z‖+c) 2 μ ≤ _
  rw [Real.norm_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  have h0 := lpNorm_add_le (g:=(fun _ : Ω=>c)) hx.norm (by norm_num)
  rw [lpNorm_norm hx.aestronglyMeasurable,lpNorm_const (by norm_num)
    (IsProbabilityMeasure.ne_zero μ),probReal_univ,Real.one_rpow,mul_one,
    Real.norm_of_nonneg (show 0≤c from Real.sqrt_nonneg _)] at h0
  exact h0

/-- Original RMS leaf-force inequality. The previously controlled
center discrepancy and entering center size are its two inputs. -/
theorem rms_leaf {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Data d) (hmode₀ : ∀ y,C.U 0≤C.U y) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (Y x : Ω→E) (hX : MemLp x 2 μ) (hD : MemLp (fun z=>Y z-x z) 2 μ) :
    let f := fun z=>gradient (scaledPotential C.U C.a) (Y z)-C.frame.force r (x z)
    MemLp f 2 μ ∧
      rms μ f≤C.a*rms μ (fun z=>Y z-x z)+C.a*r*(rms μ x+2*Real.sqrt (d:ℝ)) := by
  intro f
  let Δ := fun z=>Y z-x z
  let D := fun z=>C.a*‖Δ z‖
  let R := fun z=>C.a*r*(‖x z‖+2*Real.sqrt (d:ℝ))
  have hY : MemLp Y 2 μ := by
    have hEq : ((fun z=>Y z-x z)+x)=Y := funext (fun z=>sub_add_cancel (Y z) (x z))
    rw [←hEq]
    exact hD.add hX
  have hF : AEStronglyMeasurable f μ :=
    ((grad_lip C).continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable).sub
      ((C.frame.force_lip hr hr₁).continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
  have hD₀ : MemLp D 2 μ := hD.norm.const_mul _
  have hR₀ : MemLp R 2 μ := (hX.norm.add (memLp_const _)).const_mul _
  have hM (z:Ω) : ‖f z‖≤D z+R z := pointwise C hmode₀ hr hr₁ (Y z) (x z)
  have hRMS : MemLp f 2 μ := (hD₀.add hR₀).mono' hF (ae_of_all _ hM)
  refine ⟨hRMS,?_⟩
  have h0 := lpNorm_mono_real (hD₀.add hR₀) hM
  have h1 := lpNorm_add_le (g:=R) hD₀ (by norm_num)
  have HD : lpNorm D 2 μ=C.a*rms μ Δ := by
    change lpNorm (C.a • (fun z=>‖Δ z‖)) 2 μ=_
    rw [lpNorm_const_smul]
    change ‖C.a‖ * lpNorm (fun z=>‖Δ z‖) 2 μ=C.a*lpNorm Δ 2 μ
    rw [lpNorm_norm hD.aestronglyMeasurable,Real.norm_of_nonneg C.pars.1.le]
  have HR : lpNorm R 2 μ≤C.a*r*(rms μ x+2*Real.sqrt (d:ℝ)) := by
    change lpNorm ((C.a*r) • (fun z=>‖x z‖+2*Real.sqrt (d:ℝ))) 2 μ≤_
    rw [lpNorm_const_smul]
    change ‖C.a*r‖ * lpNorm (fun z=>‖x z‖+2*Real.sqrt (d:ℝ)) 2 μ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg C.pars.1.le hr.le)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg C.pars.1.le hr.le)
    have hh := lpNorm_add_le (g:=(fun _ : Ω=>2*Real.sqrt (d:ℝ))) hX.norm (by norm_num)
    rw [lpNorm_norm hX.aestronglyMeasurable,lpNorm_const (by norm_num)
      (IsProbabilityMeasure.ne_zero μ),probReal_univ,Real.one_rpow,mul_one,
      Real.norm_of_nonneg (show 0≤2*Real.sqrt (d:ℝ) by positivity)] at hh
    exact hh
  change lpNorm f 2 μ≤_
  exact h0.trans (h1.trans (add_le_add (le_of_eq HD) HR))
end
end ColdStartV13.VisitGaussianPhysicalLeafPrice
#print axioms ColdStartV13.VisitGaussianPhysicalLeafPrice.force_rms
#print axioms ColdStartV13.VisitGaussianPhysicalLeafPrice.pointwise
#print axioms ColdStartV13.VisitGaussianPhysicalLeafPrice.rms_leaf
