import ColdStartV13.EulerMixtureDensity

/-!
# Reference correction for entropy at zero Euler time

The same Euler kernel is applied to the reference Gibbs measure. A
pointwise Gaussian upper bound on the density ratio replaces any
pointwise convergence or Jacobian theorem at vanishing noise.
-/

namespace ColdStartV13.EulerReferenceCorrection

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Metric InformationTheory
open ColdStartV13.EulerMixtureDensity ColdStartV13.ApproxLMCTransfer
open ColdStartV13.GibbsCurvature ColdStartV13.RelativeDeBruijn ColdStartV13.ExactLMCMixing
open scoped RealInnerProductSpace ENNReal NNReal ProbabilityTheory Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A one-Lipschitz gradient gives a quadratic upper model. The nonsharp
coefficient 1 suffices for the vanishing time correction. -/
theorem simple_upper_tangent {W : E → ℝ} (hW : Differentiable ℝ W)
    (hG : LipschitzWith 1 (gradient W)) (x y : E) :
    W y ≤ W x + inner ℝ (gradient W x) (y-x) + ‖y-x‖^2 := by
  let F := fun z => W z - inner ℝ (gradient W x) z
  let s := closedBall x ‖y-x‖
  have hd (z : E) : HasFDerivAt F (fderiv ℝ W z - innerSL ℝ (gradient W x)) z :=
    (hW z).hasFDerivAt.sub (innerSL ℝ (gradient W x)).hasFDerivAt
  have hB (z : E) (hz : z ∈ s) : ‖fderiv ℝ F z‖ ≤ ‖y-x‖ := by
    rw [(hd z).fderiv]
    have he : fderiv ℝ W z - innerSL ℝ (gradient W x) =
        (toDual ℝ E) (gradient W z-gradient W x) := by
      rw [map_sub,toDual_gradient]
      rfl
    rw [he,(toDual ℝ E).norm_map]
    exact (by simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using hG.dist_le_mul z x :
      ‖gradient W z-gradient W x‖ ≤ ‖z-x‖).trans (by
          simpa only [s,mem_closedBall,dist_eq_norm] using hz)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hd z).differentiableAt)
    hB (convex_closedBall x ‖y-x‖) (mem_closedBall_self (norm_nonneg _))
    (by simpa only [s,mem_closedBall,dist_eq_norm] using le_rfl : y ∈ s)
  have hh := (le_abs_self (F y-F x)).trans (show |F y-F x| ≤ ‖y-x‖*‖y-x‖ from h)
  unfold F at hh
  rw [inner_sub_right]
  nlinarith only [hh]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise exponent bound for the actual Eulerized Gibbs density.
The completion of the square uses the new variance v=2t/(1−2t). -/
theorem euler_reference_exponent {W : E → ℝ} (hW : Differentiable ℝ W)
    (hC : StrongConvexOn univ 0 W) (hG : LipschitzWith 1 (gradient W))
    {t : ℝ} (ht : 0 < t) (ht' : t < 1/2) (x y : E) :
    let g := gradient W
    let b := 1-2*t
    let v := 2*t/b
    let c := y-(t/b) • g y
    W y - (t/(4*b))*‖g y‖^2 + ‖x-c‖^2/(2*v) ≤
      W x + ‖eulerMean g t x-y‖^2/(4*t) := by
  intro g b v c
  have hb : 0 < b := by dsimp only [b]; linarith
  have hv : 0 < v := by dsimp only [v]; positivity
  have hU := simple_upper_tangent hW hG x y
  have hL := ProxEllipsoid.strong_tangent hC hW y x
  rw [← toDual_gradient] at hL
  change W y + inner ℝ (g y) (x-y) + (0:ℝ)/2*‖x-y‖^2 ≤ W x at hL
  have h_expand : ‖eulerMean g t x-y‖^2 / (4*t) =
      ‖x-y‖^2/(4*t) + inner ℝ (g x) (y-x)/2 + (t/4)*‖g x‖^2 := by
    rw [show eulerMean g t x-y = (x-y)-t • g x by unfold eulerMean; abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      real_inner_comm (g x) (x-y)]
    have he : inner ℝ (g x) (y-x) = -inner ℝ (g x) (x-y) := by
      rw [← inner_neg_right]
      congr 1
      abel
    rw [he]
    field_simp
    ring
  have h_square : ‖x-c‖^2/(2*v) - (t/(4*b))*‖g y‖^2 =
      b*‖x-y‖^2/(4*t) + inner ℝ (g y) (x-y)/2 := by
    have hab : 0 < t/b := div_pos ht hb
    rw [show x-c = (x-y)+(t/b) • g y by unfold c; abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hab, real_inner_comm (g y) (x-y)]
    dsimp only [v]
    field_simp
    ring
  rw [h_expand]
  have he : W y - (t/(4*b))*‖g y‖^2 + ‖x-c‖^2/(2*v) =
      W y + b*‖x-y‖^2/(4*t) + inner ℝ (g y) (x-y)/2 := by linarith only [h_square]
  rw [he]
  have hcomb : b*‖x-y‖^2/(4*t) = ‖x-y‖^2/(4*t)-‖x-y‖^2/2 := by
    unfold b; field_simp; ring
  rw [hcomb]
  change W y ≤ W x+inner ℝ (g x) (y-x)+‖y-x‖^2 at hU
  rw [norm_sub_rev y x] at hU
  nlinarith only [hU,hL,mul_nonneg (show 0 ≤ t/4 by positivity) (sq_nonneg ‖g x‖)]

omit [CompleteSpace E] in
/-- Unit Lebesgue mass of a centered normalized heat Gaussian. -/
theorem heatGaussian_mass {v : ℝ} (hv : 0 < v) (c : E) :
    Integrable (fun x => HeatEquation.prefactor E v*Real.exp (-‖x-c‖^2/(2*v)))
      (volume : Measure E) ∧
    (∫ x, HeatEquation.prefactor E v*Real.exp (-‖x-c‖^2/(2*v)) ∂(volume : Measure E)) = 1 := by
  let γ := fun x => HeatEquation.prefactor E v*Real.exp (-‖x-c‖^2/(2*v))
  have he : HeatEquation.density (Measure.dirac c) v = γ := by
    funext x
    unfold HeatEquation.density HeatEquation.normalizer HeatEquation.weight γ
    rw [integral_dirac]
    rw [norm_sub_rev c x]
  have hI := HeatEquation.density_integrable_volume (Measure.dirac c) hv
  rw [he] at hI
  refine ⟨hI, ?_⟩
  have hm := HeatEquation.gaussian_observation_density (Measure.dirac c) hv
  rw [he] at hm
  let T := fun x : E×E => x.1+Real.sqrt v • x.2
  have hT : AEMeasurable T ((Measure.dirac c).prod (stdGaussian E)) := by unfold T; fun_prop
  have hprob := ((Measure.isProbabilityMeasure_map_iff hT).2 inferInstance).measure_univ
  change ((Measure.dirac c).prod (stdGaussian E)).map (fun x => x.1+Real.sqrt v • x.2) univ = 1 at hprob
  have hγ (x : E) : 0 ≤ γ x := by unfold γ HeatEquation.prefactor; positivity
  rw [hm,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hγ)] at hprob
  have h := congrArg ENNReal.toReal hprob
  rw [ENNReal.toReal_ofReal (integral_nonneg hγ),ENNReal.toReal_one] at h
  exact h

/-- Quantitative domination of the Eulerized Gibbs reference. -/
theorem euler_reference_density_upper {W : E → ℝ} (hW : Differentiable ℝ W)
    (hC : StrongConvexOn univ 0 W) (hG : LipschitzWith 1 (gradient W))
    (hWI : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (ht' : t < 1/2) (y : E) :
    let g := gradient W
    let b := 1-2*t
    let c := t/(4*b)
    density g (gibbs W) t y ≤
      ((Real.sqrt b)⁻¹)^Module.finrank ℝ E * Real.exp (c*‖g y‖^2) *
        (Real.exp (-W y)/partition W) := by
  intro g b C
  let v := 2*t/b
  let center := y-(t/b) • g y
  let γ := fun x => HeatEquation.prefactor E v*Real.exp (-‖x-center‖^2/(2*v))
  let L := HeatEquation.prefactor E (2*t)/HeatEquation.prefactor E v
  have hb : 0 < b := by dsimp only [b]; linarith
  have hv : 0 < v := by dsimp only [v]; positivity
  have hZ : 0 < partition W := partition_pos hW.continuous hWI
  have hv' : 0 < HeatEquation.prefactor E v := by unfold HeatEquation.prefactor; positivity
  have ht'c := prefactor_pos (E:=E) t ht
  have ⟨hγ,mγ⟩ := heatGaussian_mass hv center
  have hg := hG.continuous.measurable
  have hπ := gibbs_probability hWI
  have hK := kernel_integrable g hg (gibbs W) ht y
  have hi : Integrable (fun x => kernel g t y x*Real.exp (-W x)) (volume : Measure E) := by
    have h := (integrable_tilted_iff hWI _).mp hK
    simpa only [smul_eq_mul,mul_comm] using h
  have hDen : density g (gibbs W) t y =
      (∫ x, kernel g t y x*Real.exp (-W x) ∂(volume : Measure E))/partition W := by
    rw [density,gibbs,integral_tilted, ← integral_div]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change Real.exp (-W x)/partition W*kernel g t y x = _
    ring
  have hp (x : E) : kernel g t y x*Real.exp (-W x) ≤
      L * Real.exp (C*‖g y‖^2-W y) * γ x := by
    have he := euler_reference_exponent hW hC hG ht ht' x y
    change W y-C*‖g y‖^2+‖x-center‖^2/(2*v) ≤ W x+‖eulerMean g t x-y‖^2/(4*t) at he
    have h := Real.exp_le_exp.mpr (show -‖eulerMean g t x-y‖^2/(4*t)+ -W x ≤
      C*‖g y‖^2-W y+-‖x-center‖^2/(2*v) by
        simp only [neg_div]
        linarith only [he])
    unfold kernel γ L
    rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, ← mul_assoc _ (HeatEquation.prefactor E v) (Real.exp _),
      show HeatEquation.prefactor E (2*t) / HeatEquation.prefactor E v * Real.exp (C*‖g y‖^2-W y) *
        HeatEquation.prefactor E v = HeatEquation.prefactor E (2*t)*Real.exp (C*‖g y‖^2-W y) by field_simp]
    rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left h ht'c.le
  have hn := integral_mono hi (hγ.const_mul (L * Real.exp (C*‖g y‖^2-W y))) hp
  rw [integral_const_mul,mγ,mul_one] at hn
  have hLn : L = ((Real.sqrt b)⁻¹)^Module.finrank ℝ E := by
    have harg : 2*Real.pi*v = (2*Real.pi*(2*t))/b := by unfold v; ring
    unfold L HeatEquation.prefactor
    rw [harg,Real.sqrt_div (by positivity),← div_pow]
    congr 1
    have hs : 0 < Real.sqrt (2*Real.pi*(2*t)) := by positivity
    have hz : 0 < Real.sqrt b := by positivity
    field_simp
  rw [hDen]
  apply (div_le_div_of_nonneg_right hn hZ.le).trans_eq
  rw [hLn,sub_eq_add_neg,Real.exp_add]
  ring

end
end ColdStartV13.EulerReferenceCorrection
