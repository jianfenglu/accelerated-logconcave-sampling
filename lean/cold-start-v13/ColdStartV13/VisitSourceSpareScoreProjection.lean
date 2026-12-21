
import ColdStartV13.VisitSpareMehlerProjection
import ColdStartV13.VisitPhysicalSourceKernels
import ColdStartV13.ComparisonPhaseMeasurable

/-! Proposed next pointwise wiring after strict Mehler projection.
The high law is the actual source conditional spare kernel.
All retained Hessian factors are represented by a fixed tested direction
during the conditional OU transition. No global bound is asserted. -/
namespace ColdStartV13.VisitSourceSpareScoreProjection
open Set Filter MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPhysicalSourceKernels
open ColdStartV13.VisitMomentumSemigroup ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.OUIntegratedMark ColdStartV13.OUJointMark
open ColdStartV13.VisitSpareMehlerProjection
open ColdStartV13.VisitParametricRetainedMap ColdStartV13.ComparisonPhaseMeasurable
open ColdStartV13.HeatNoiseScore ColdStartV13.RelativeDeBruijn
open scoped InnerProduct ContDiff
noncomputable section

variable {A I : Type*} [MeasurableSpace A] [Fintype I]
local notation "X" => V I

def spareCovector (ν : Measure X) (c p : ℝ) (y u : X) : ℝ :=
  fderiv ℝ (ell ν (absoluteGain c p)) y u / Real.sqrt (spareVariance c p)

theorem actual_physical_spare_relative_projection (ν : Measure X) [IsProbabilityMeasure ν]
    {c p v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (hp : 10≤p) (hpv : p<v)
    (y u : X) :
    spareCovector ν c p y u =
      ouMark (physicalMomentumLaw ν c v) (fun w => spareCovector ν c v w u)
        (ouPrecisionClock c v p) y := by
  let τ := ouPrecisionClock c v p
  let β := absoluteGain c v
  let βp := absoluteGain c p
  let ρ := Real.sqrt (1-c)
  have hρ : 0<ρ := Real.sqrt_pos.mpr (by linarith)
  have hβ₀ : 0<β := physical_gain_positive hc₀ hc₁ (hp.trans hpv.le)
  have hβ : β^2<1 := by
    have hV := physical_noise_lower hc₀ hc₁ (hp.trans hpv.le)
    have hv : 0<v := by linarith
    unfold physicalNoiseVariance at hV
    have hh : 0 < 1-(absoluteGain c v)^2 :=
      (show 0<(1:ℝ)/(2*v) by positivity).trans_le hV
    exact sub_pos.mp hh
  have hτ : 0<τ := clock_image_positive hc₀ hc₁ hp le_rfl hpv ⟨p,⟨le_rfl,le_rfl⟩,rfl⟩
  have hG : exp (-τ)*β=βp := by
    rw [clock_gain_matches hc₀ hc₁ hp hpv.le, ← actual_gain_ratio hc₁ hc₀ hp hpv.le]
    exact div_mul_cancel₀ _ hβ₀.ne'
  have hr (j : ℝ) : √(spareVariance c j) = ρ*absoluteGain c j := by
    change √(spareVariance c j) = ρ*(√(spareVariance c j)/ρ)
    field_simp [hρ.ne']
  have hNorm := actual_normalized_lower_score_projected ν hτ hβ₀ hβ y u
  change fderiv ℝ (ell ν (exp (-τ)*β)) y u/(exp (-τ)*β) =
    ouMark (retainedLaw ν β) (fun w => fderiv ℝ (ell ν β) w u/β) τ y at hNorm
  rw [hG] at hNorm
  have hLaw : physicalMomentumLaw ν c v = retainedLaw ν β :=
    physical_law_is_absolute_observation ν c v
  rw [hLaw]
  unfold spareCovector
  simp_rw [hr]
  have hDiv (q a : ℝ) : q/(ρ*a)=q/a/ρ := by rw [div_div,mul_comm a ρ]
  simp_rw [hDiv]
  rw [hNorm]
  unfold ouMark heatMark
  exact (integral_div _ _).symm

theorem actual_spare_kernel_relative_projection (K : Kernel A X) [IsMarkovKernel K]
    {c : A→ℝ} (hc : Measurable c) {m : A→X} (hm : Measurable m)
    {p v : ℝ} (hp : 10≤p) (hpv : p<v)
    (R : A) (hc₀ : 0≤c R) (hc₁ : c R≤1/128) (y u : X) :
    let ν := sourceSparePrior K c m R
    spareCovector ν (c R) p y u =
      ouMark (sourceSpareKernel K c m v R) (fun w => spareCovector ν (c R) v w u)
        (ouPrecisionClock (c R) v p) y := by
  intro ν
  let : IsMarkovKernel (sourceSparePrior K c m) := sourceSparePrior_markov K hc hm
  let : IsProbabilityMeasure ν := inferInstance
  rw [sourceSpareKernel_apply K hc hm v R (by linarith)]
  exact actual_physical_spare_relative_projection ν hc₀ hc₁ hp hpv y u

/-- Actual reference-relative log-density jet, with the Gaussian reference
term made explicit in the measurable parameter-dependent heat score. -/
theorem retained_likelihood_covector_eq (ν : Measure X) [IsProbabilityMeasure ν]
    {β : ℝ} (hβ : β^2<1) (y u : X) :
    fderiv ℝ (ell ν β) y u =
      inner ℝ (logDensityScore (RetainedWarmLikelihood.scaledPrior ν β) (1-β^2) y+y) u := by
  let σ := 1-β^2
  let P := RetainedWarmLikelihood.scaledPrior ν β
  let L := fun z => Real.log (HeatEquation.density P σ z)
  have hv : 0<σ := sub_pos.mpr hβ
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun z : X => β • z) ν by fun_prop)).mpr inferInstance
  have hQ : HasFDerivAt (fun z : X => ‖z‖^2/2) (innerSL ℝ y) y := by
    have h := (hasFDerivAt_id y).norm_sq.const_mul (1/2:ℝ)
    have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun z => by
      change ‖z‖^2/2 = (1/2:ℝ)*‖z‖^2
      ring)
    refine h'.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,id_eq,smul_apply,smul_eq_mul]
    ring
  obtain ⟨hD,hPos⟩ := HeatEquation.gaussian_density_contDiff_pos P hv
  have hL : DifferentiableAt ℝ L y :=
    (hD.log (fun z => (hPos z).ne')).differentiable (by norm_num) y
  have hE : fderiv ℝ (ell ν β) y = fderiv ℝ L y+innerSL ℝ y :=
    ((hL.hasFDerivAt.sub_const (Real.log (HeatEquation.prefactor X 1))).add hQ).fderiv
  rw [hE,add_apply,innerSL_apply_apply,inner_add_left]
  congr 1
  unfold logDensityScore
  rw [← toDual_apply_apply,LinearIsometryEquiv.apply_symm_apply]

/-- Retained direction u is allowed to depend measurably on the full retained
row. The precision and squared retained column norm may both vary with it. -/
theorem spareCovector_measurable (K : Kernel A X) [IsMarkovKernel K]
    {c p : A→ℝ} (hc : Measurable c) (hp : Measurable p)
    (hc₀ : ∀ R,0≤c R) (hc₁ : ∀ R,c R≤1/128) (hp₀ : ∀ R,10≤p R)
    {u : A→X} (hu : Measurable u) :
    Measurable (fun z : A×X => spareCovector (K z.1) (c z.1) (p z.1) z.2 (u z.1)) := by
  let β := fun R => absoluteGain (c R) (p R)
  let v := fun R => 1-(β R)^2
  have hmσ : Measurable (fun R => spareVariance (c R) (p R)) := by unfold spareVariance; fun_prop
  have hb : Measurable β := by
    unfold β absoluteGain
    exact (Real.continuous_sqrt.measurable.comp hmσ).div
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub hc))
  have hv : Measurable v := measurable_const.sub (hb.pow_const 2)
  have hv₀ (R : A) : 0<v R :=
    (show 0<(1:ℝ)/(2*p R) by have := hp₀ R; positivity).trans_le
      (physical_noise_lower (hc₀ R) (hc₁ R) (hp₀ R))
  let S := retainingMap K (fun z : A×X => β z.1 • z.2)
  have hS : Measurable (fun z : A×X => β z.1 • z.2) := (hb.comp measurable_fst).smul measurable_snd
  let : IsMarkovKernel S := retainingMap_markov K hS
  have hMeas := parameterHeatScore_measurable S hv
  have hAct : (fun z : A×X => spareCovector (K z.1) (c z.1) (p z.1) z.2 (u z.1)) =
      fun z => (inner ℝ (parameterHeatScore S v z+z.2) (u z.1)) / √(spareVariance (c z.1) (p z.1)) := by
    funext z
    have hβ : (β z.1)^2<1 := sub_pos.mp (hv₀ z.1)
    have heq : S z.1 = RetainedWarmLikelihood.scaledPrior (K z.1) (β z.1) := retainingMap_apply K hS z.1
    unfold spareCovector parameterHeatScore
    rw [retained_likelihood_covector_eq (K z.1) hβ, ite_eq_left (hv₀ z.1),heq]
  rw [hAct]
  exact (continuous_inner.measurable.comp ((hMeas.add measurable_snd).prodMk
    (hu.comp measurable_fst))).div (Real.continuous_sqrt.measurable.comp (hmσ.comp measurable_fst))

/-- The measurable actual score on both selected source kernels, with the
pointwise normalized projection identity at every retained context. -/
theorem source_spare_measurable_mark (K : Kernel A X) [IsMarkovKernel K]
    {c : A→ℝ} (hc : Measurable c) {m : A→X} (hm : Measurable m)
    {p v : ℝ} (hp : 10≤p) (hpv : p<v)
    (hc₀ : ∀ R,0≤c R) (hc₁ : ∀ R,c R≤1/128)
    {u : A→X} (hu : Measurable u) :
    let ν := sourceSparePrior K c m
    Measurable (fun z : A×X => spareCovector (ν z.1) (c z.1) p z.2 (u z.1)) ∧
    Measurable (fun z : A×X => spareCovector (ν z.1) (c z.1) v z.2 (u z.1)) ∧
    ∀ R y, spareCovector (ν R) (c R) p y (u R) =
      ouMark (sourceSpareKernel K c m v R) (fun w => spareCovector (ν R) (c R) v w (u R))
        (ouPrecisionClock (c R) v p) y := by
  intro ν
  let : IsMarkovKernel ν := sourceSparePrior_markov K hc hm
  exact ⟨spareCovector_measurable ν hc measurable_const hc₀ hc₁ (fun _ => hp) hu,
    spareCovector_measurable ν hc measurable_const hc₀ hc₁ (fun _ => hp.trans hpv.le) hu,
    fun R y => actual_spare_kernel_relative_projection K hc hm hp hpv R (hc₀ R) (hc₁ R) y (u R)⟩

end
end ColdStartV13.VisitSourceSpareScoreProjection
