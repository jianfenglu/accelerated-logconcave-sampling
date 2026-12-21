import ColdStartV13.GainFlow
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Time-dependent weak tests for the actual gain law

The temporal term is obtained by dominated convergence using only a bound on
the derivative of the test, not a moment bound on the time-varying
observation derivative. The spatial term uses the checked exact velocity.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianObservation
open ColdStartV13.GaussianObservationTwo ColdStartV13.GainPath ColdStartV13.GainFlow
open scoped NNReal Topology

namespace ColdStartV13.GainMovingTest

section Generic

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : Type*} [MeasurableSpace A]

/-- Differentiating only the explicit time slot, while the spatial input can
move along any pointwise differentiable path. -/
theorem integral_time_slot_hasDerivAt (μ : Measure A) [IsFiniteMeasure μ]
    (φ : ℝ×W → ℝ) (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ p, ‖φ p‖ ≤ B) (hC : ∀ p, ‖fderiv ℝ φ p‖ ≤ C)
    (Z : ℝ → A → W) (hZm : ∀ s, AEStronglyMeasurable (Z s) μ)
    (t : ℝ) (hZd : ∀ a, DifferentiableAt ℝ (fun s => Z s a) t) :
    HasDerivAt (fun s => ∫ a, φ (s,Z s a)-φ (t,Z s a) ∂μ)
      (∫ a, fderiv ℝ φ (t,Z t a) ((1:ℝ),0) ∂μ) t := by
  let Δ := fun s a => φ (s,Z s a)-φ (t,Z s a)
  let Q := fun s a => (s-t)⁻¹ * Δ s a
  have hφd := hφ.differentiable (by norm_num)
  have hφm (s u : ℝ) : AEStronglyMeasurable (fun a => φ (u,Z s a)) μ :=
    (hφ.continuous.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable (hZm s)
  have hφi (s u : ℝ) : Integrable (fun a => φ (u,Z s a)) μ :=
    Integrable.of_bound (hφm s u) B (Filter.Eventually.of_forall (fun a => hB (u,Z s a)))
  have hbound (s : ℝ) (a : A) : ‖Q s a‖ ≤ C := by
    by_cases he : s = t
    · simp [Q,he, (norm_nonneg _).trans (hC (t,Z s a))]
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le (f:=φ) (𝕜:=ℝ)
      (s:=Set.univ) (fun p _ => hφd p) (fun p _ => hC p) (convex_univ)
      (Set.mem_univ (t,Z s a)) (Set.mem_univ (s,Z s a))
    have hsub : ‖Δ s a‖ ≤ C*‖s-t‖ := by
      simpa only [Δ,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
        max_eq_left (norm_nonneg _)] using hh
    have hn : 0 < ‖s-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    simp only [Q,norm_mul,norm_inv]
    exact (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hn.le)).trans_eq
      (by rw [mul_comm C,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul])
  have hp (a : A) :
      Filter.Tendsto (fun s => Q s a) (𝓝[≠] t) (𝓝 (fderiv ℝ φ (t,Z t a) ((1:ℝ),0))) := by
    let p := fun s => φ (s,Z s a)
    let q := fun s => φ (t,Z s a)
    let v := deriv (fun s => Z s a) t
    let D := fderiv ℝ φ (t,Z t a)
    have hz : HasDerivAt (fun s => Z s a) v t := (hZd a).hasDerivAt
    have hp' : HasDerivAt p (D ((1:ℝ),v)) t :=
      (hφd _).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hz)
    have hq' : HasDerivAt q (D ((0:ℝ),v)) t :=
      (hφd _).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t t).prodMk hz)
    have hd : HasDerivAt (p-q) (D ((1:ℝ),0)) t :=
      (hp'.sub hq').congr_deriv (by rw [← map_sub]; simp)
    convert hd.tendsto_slope using 1
    ext s
    simp [Q,Δ,slope_def_module,p,q]
  have hqM : ∀ s, AEStronglyMeasurable (Q s) μ :=
    fun s => ((hφm s s).sub (hφm s t)).const_mul ((s-t)⁻¹)
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun _ => C)
    (Filter.Eventually.of_forall hqM)
    (Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall (hbound s))
    (integrable_const C) (Filter.Eventually.of_forall hp)
  apply hasDerivAt_iff_tendsto_slope.mpr
  convert hlim using 1
  ext s
  have ht : ∫ a, Δ t a ∂μ = 0 := by simp [Δ]
  rw [slope_def_module]
  change (s-t)⁻¹ * ((∫ a, Δ s a ∂μ) - ∫ a, Δ t a ∂μ) = ∫ a, Q s a ∂μ
  rw [ht,sub_zero]
  exact (integral_const_mul _ _).symm

end Generic

section Actual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private noncomputable local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace

/-- The actual observation law satisfies the continuity equation against
bounded jointly C¹ tests with bounded derivative, including their
explicit temporal derivative. -/
theorem gainPath_weak_moving_test {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r : ℝ} (hr : 0 < r)
    (φ : ℝ×(E×E) → ℝ) (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ p, ‖φ p‖ ≤ B) (hC : ∀ p, ‖fderiv ℝ φ p‖ ≤ C)
    (G : ℝ → Gain) (hG : ContDiff ℝ 1 G) (t : ℝ) (hbase : G t ∈ disk) :
    let μ := gibbs F
    let ν := fun s => (pairObservationJoint μ x r (G s).1 (G s).2).fst
    let v := actualVelocity μ F r x G t
    HasDerivAt (fun s => ∫ z, φ (s,z) ∂ν s)
      ((∫ z, fderiv ℝ φ (t,z) ((1:ℝ),0) ∂ν t) +
       ∫ z, fderiv ℝ (fun y => φ (t,y)) z (v z) ∂ν t) t := by
  intro μ ν v
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let p := posterior μ r x
  let Γ := (stdGaussian E).prod (stdGaussian E)
  let source := p.prod Γ
  let Z := fun s (q : Source E) => gainOperator r (G s) (q.1-x,q.2)
  let : IsProbabilityMeasure p := (ColdStartV13.PosteriorMoments.position_memLp μ hr x).1
  have hM (s : ℝ) : AEStronglyMeasurable (Z s) source := by
    have hc : Continuous (Z s) := (gainOperator r (G s)).continuous.comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd)
    exact hc.stronglyMeasurable.aestronglyMeasurable
  have hd (q : Source E) : DifferentiableAt ℝ (fun s => Z s q) t := by
    have h₁ := ((gainOperator_contDiffOn (E:=E) r).contDiffAt (disk_open.mem_nhds hbase)).differentiableAt
      (by norm_num : (1:WithTop ℕ∞) ≠ 0)
    exact ((ContinuousLinearMap.apply ℝ (E×E) (q.1-x,q.2)).differentiableAt.comp t
      (h₁.comp t (hG.differentiable (by norm_num) t)))
  have hUt := integral_time_slot_hasDerivAt source φ hφ hB hC Z hM t hd
  have hmap (s : ℝ) (hs : G s ∈ disk) : ν s = Measure.map (Z s) source :=
    pair_marginal_gainOperator μ x r hs
  have hφd := hφ.differentiable (by norm_num)
  have hFD := (contDiff_one_iff_fderiv.mp hφ).2
  have hdtc : Continuous (fun z : E×E => fderiv ℝ φ (t,z) ((1:ℝ),(0:E×E))) :=
    (hFD.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hZt : Measurable (Z t) :=
    ((gainOperator r (G t)).continuous.comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd)).measurable
  rw [← integral_map hZt.aemeasurable hdtc.stronglyMeasurable.aestronglyMeasurable, ← hmap t hbase] at hUt
  have hUt' : HasDerivAt (fun s => ∫ z, φ (s,z)-φ (t,z) ∂ν s)
    (∫ z, fderiv ℝ φ (t,z) ((1:ℝ),0) ∂ν t) t := by
    apply hUt.congr_of_eventuallyEq
    filter_upwards [hG.continuous.continuousAt (disk_open.mem_nhds hbase)] with s hs
    have hZs : Measurable (Z s) :=
      ((gainOperator r (G s)).continuous.comp
        ((continuous_fst.sub continuous_const).prodMk continuous_snd)).measurable
    have hc : Continuous (fun z : E×E => φ (s,z)-φ (t,z)) :=
      (hφ.continuous.comp (continuous_const.prodMk continuous_id)).sub
        (hφ.continuous.comp (continuous_const.prodMk continuous_id))
    rw [hmap s hs,integral_map hZs.aemeasurable hc.stronglyMeasurable.aestronglyMeasurable]
  let ψ := fun z : E×E => φ (t,z)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hψD (z : E×E) : ‖fderiv ℝ ψ z‖ ≤ C := by
    let j : E×E →L[ℝ] ℝ×(E×E) := (0 : E×E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
    have hj (w : E×E) : j w = ((0:ℝ),w) := rfl
    have hjb : ‖j‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      simp [hj,Prod.norm_def]
    have he : fderiv ℝ ψ z = (fderiv ℝ φ (t,z)).comp j := by
      have hJ : HasFDerivAt (fun z : E×E => (t,z)) j z :=
        (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
      exact ((hφd _).hasFDerivAt.comp z hJ).fderiv
    rw [he]
    exact ((fderiv ℝ φ (t,z)).opNorm_comp_le j).trans
      ((mul_le_mul (hC _) hjb (ContinuousLinearMap.opNorm_nonneg _)
        ((ContinuousLinearMap.opNorm_nonneg (fderiv ℝ φ (t,z))).trans (hC _))).trans_eq (mul_one _))
  have hv := gainPath_weak_velocity hF hL hZ x hr ψ hψ
    (fun z => hB (t,z)) hψD G ((hG.differentiable (by norm_num) t).hasDerivAt) hbase
  have hsum := hUt'.add hv
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hG.continuous.continuousAt (disk_open.mem_nhds hbase)] with s hs
  have : IsProbabilityMeasure (ν s) := by rw [hmap s hs]; exact (Measure.isProbabilityMeasure_map_iff (hM s).aemeasurable).2 inferInstance
  have hi (u : ℝ) : Integrable (fun z : E×E => φ (u,z)) (ν s) :=
    Integrable.of_bound
      ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.aestronglyMeasurable)
      B (Filter.Eventually.of_forall (fun z => hB (u,z)))
  change (∫ z, φ (s,z) ∂ν s) = (∫ z, φ (s,z)-φ (t,z) ∂ν s)+(∫ z, φ (t,z) ∂ν s)
  rw [integral_sub (hi s) (hi t), sub_add_cancel]

end Actual

end ColdStartV13.GainMovingTest
