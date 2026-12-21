import ColdStartV13.VisitMatrixPosterior
import ColdStartV13.HeatCommutation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Finite-dimensional differentiability of the actual OU posterior
of a bounded measurable mark by signed reweighting of the prior. -/
namespace ColdStartV13.VisitMatrixMarkSmooth
open MeasureTheory ProbabilityTheory Real Set
open ColdStartV13.HeatEquation ColdStartV13.OUJointMark ColdStartV13.OUIntegratedMark
open ColdStartV13.GaussianConvolution
open scoped ContDiff ENNReal
open private normalizer_contDiff from ColdStartV13.HeatCommutation
open private normalizer_pos from ColdStartV13.HeatEquation
open private clock_pos from ColdStartV13.OUIntegratedMark
open private markNumerator_integrable from ColdStartV13.OUJointMark
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem finite_normalizer_c2 (p : Measure E) [IsFiniteMeasure p] {u : ℝ} (hu : 0 < u) :
    ContDiff ℝ 2 (normalizer p u) := by
  let q : FiniteMeasure E := ⟨p,inferInstance⟩
  let ν : Measure E := q.normalize
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hq : p = ((q.mass : ℝ≥0∞) • ν) := by
    exact congrArg (fun m : FiniteMeasure E => (m : Measure E)) q.self_eq_mass_smul_normalize
  have he : normalizer p u = fun y => (q.mass:ℝ)*normalizer ν u y := by
    funext y
    unfold normalizer
    rw [hq,integral_smul_measure]
    rfl
  rw [he]
  exact contDiff_const.mul (normalizer_contDiff ν hu)

private theorem nonneg_numerator_c2 (p : Measure E) (g : E → ℝ)
    (hg : Integrable g p) (hg₀ : ∀ x, 0 ≤ g x) {u : ℝ} (hu : 0 < u) :
    ContDiff ℝ 2 (fun y => ∫ x, weight u y x*g x ∂p) := by
  let q := p.withDensity (ENNReal.ofReal ∘ g)
  have : IsFiniteMeasure q := isFiniteMeasure_withDensity_ofReal hg.2
  have he : (fun y => ∫ x, weight u y x*g x ∂p) = normalizer q u := by
    funext y
    unfold normalizer q
    change _ = ∫ x, weight u y x ∂p.withDensity (fun x => ENNReal.ofReal (g x))
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hg.aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [ENNReal.toReal_ofReal (hg₀ x),smul_eq_mul,mul_comm]
  rw [he]
  exact finite_normalizer_c2 q hu

theorem scalar_heat_mark_c2 (p : Measure E) [IsProbabilityMeasure p] (g : E → ℝ)
    (hg : Integrable g p) {u : ℝ} (hu : 0 < u) :
    ContDiff ℝ 2 (fun y => heatMark p g (u,y)) := by
  let gPos := fun x => max (g x) 0
  let gNeg := fun x => max (-g x) 0
  have hp : Integrable gPos p := hg.pos_part
  have hn : Integrable gNeg p := hg.neg.pos_part
  have hF : (fun y => heatMark p g (u,y)) =
      (fun y => ((∫ x, weight u y x*gPos x ∂p)-(∫ x, weight u y x*gNeg x ∂p))/normalizer p u y) := by
    funext y
    unfold heatMark GaussianConvolution.posterior
    rw [Real.sq_sqrt hu.le,integral_tilted]
    have hi (h : E → ℝ) (hI : Integrable h p) : Integrable (fun x => weight u y x*h x) p := by
      simpa only [smul_eq_mul] using (markNumerator_integrable hI (z:=(u,y)) hu)
    rw [←integral_sub (hi _ hp) (hi _ hn), ←integral_div]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change (weight u y x / normalizer p u y) * g x =
      (weight u y x*gPos x-weight u y x*gNeg x)/normalizer p u y
    have hgD : g x = gPos x-gNeg x := by
      dsimp [gPos,gNeg]
      rcases le_total (g x) 0 with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
        ring
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
        ring
    nth_rw 1 [hgD]
    ring
  rw [hF]
  exact ((nonneg_numerator_c2 p gPos hp (fun _ => le_max_right _ _) hu).sub
    (nonneg_numerator_c2 p gNeg hn (fun _ => le_max_right _ _) hu)).div
    (normalizer_contDiff p hu) (fun y => (normalizer_pos p hu y).ne')

variable {I : Type*} [Fintype I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
set_option maxHeartbeats 1500000 in
theorem matrix_heat_mark_c2 (p : Measure E) [IsProbabilityMeasure p] (f : E → Mat I)
    (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C) {u : ℝ} (hu : 0 < u) :
    ContDiff ℝ 2 (fun y => heatMark p f (u,y)) := by
  let g (i : I×I) := fun x => EuclideanSpace.proj i (f x)
  let O := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I×I => ℝ)
  have he (i : I×I) (y : E) : (heatMark p f (u,y)) i = heatMark p (g i) (u,y) := by
    let ν := GaussianConvolution.posterior p √u y
    have hν : IsProbabilityMeasure ν := by
      unfold ν
      rw [←ColdStartV13.GaussianPosterior.posteriorKernel_apply p √u y]
      let := ColdStartV13.GaussianPosterior.posteriorKernel_markov p (sqrt_pos.mpr hu)
      infer_instance
    have hfI : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hB)
    change EuclideanSpace.proj i (∫ x, f x ∂ν) = ∫ x, (EuclideanSpace.proj i) (f x) ∂ν
    exact ((EuclideanSpace.proj i).integral_comp_comm hfI).symm
  have hI : Integrable f p := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hB)
  have hC : ContDiff ℝ 2 (fun y => O (heatMark p f (u,y))) := by
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ 2 (fun y => (heatMark p f (u,y)) i)
    simp_rw [he]
    have hgi : Integrable (g i) p := by unfold g; exact (EuclideanSpace.proj (𝕜:=ℝ) i).integrable_comp hI
    exact scalar_heat_mark_c2 p (g i) hgi hu
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using O.symm.contDiff.comp hC

theorem matrix_ou_mark_c2 (p : Measure E) [IsProbabilityMeasure p] (f : E → Mat I)
    (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (ouMark p f t) := by
  exact (matrix_heat_mark_c2 p f hf hB (clock_pos ht)).comp (contDiff_const.smul contDiff_id)

end
end ColdStartV13.VisitMatrixMarkSmooth
