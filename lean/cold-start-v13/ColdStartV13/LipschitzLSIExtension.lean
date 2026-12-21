import ColdStartV13.BoundedLipschitzMollify
import ColdStartV13.TransportOfLipschitzLSI
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Extension of the smooth exponential log-Sobolev inequality to bounded
Lipschitz tests. Both the entropy and Fisher terms converge by dominated
convergence, with the same constant.
-/

namespace ColdStartV13.LipschitzLSIExtension
open MeasureTheory Filter Set
open ColdStartV13.BoundedLipschitzMollify ColdStartV13.TransportOfLipschitzLSI
open scoped Topology NNReal BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def exponentialTestInequality (q : Measure E) (h : ℝ) (w : E → ℝ) : Prop :=
  (∫ x, w x * Real.exp (w x) ∂q) - (∫ x, Real.exp (w x) ∂q) *
    Real.log (∫ x, Real.exp (w x) ∂q) ≤
     (1/(2*h)) * ∫ x, ‖fderiv ℝ w x‖^2*Real.exp (w x) ∂q

/-- It is enough to prove the exponential test inequality for bounded smooth
functions with globally Lipschitz gradient; bounded Lipschitz is the
consequence actually used by BGL. -/
theorem lipschitzLSI_of_smooth_bounded (q H : Measure E) [IsProbabilityMeasure q]
    [H.IsAddHaarMeasure] (hq : q ≪ H) {h : ℝ}
    (hLSI : ∀ (w : E → ℝ) (M : ℝ) (K A : ℝ≥0),
      (∀ x, ‖w x‖ ≤ M) → ContDiff ℝ (⊤ : ℕ∞) w →
      LipschitzWith K w → LipschitzWith A (fderiv ℝ w) →
      exponentialTestInequality q h w) :
    LipschitzExponentialLSI q h := by
  intro w K hw
  obtain ⟨g,hc,hB,hL,hA,ht,hdt⟩ := exists_smooth_approximation (μ := H) w hw
  let M := ‖w‖
  have hnorm (n : ℕ) (x : E) : g n x ≤ M := (Real.le_norm_self _).trans (hB n x)
  have hgD (n : ℕ) (x : E) : ‖fderiv ℝ (g n) x‖ ≤ (K:ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ (hL n)
  have hED : ∀ᵐ x ∂q, Tendsto (fun n => fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ w x)) :=
    hq.ae_le hdt
  have hE : Tendsto (fun n => ∫ x, Real.exp (g n x) ∂q) atTop
      (𝓝 (∫ x, Real.exp (w x) ∂q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp M)
      (fun n => (hc n).continuous.measurable.exp.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun n => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (hnorm n x)
    · exact Filter.Eventually.of_forall fun x => (Real.continuous_exp.tendsto _).comp (ht x)
  have hP : Tendsto (fun n => ∫ x, g n x*Real.exp (g n x) ∂q) atTop
      (𝓝 (∫ x, w x*Real.exp (w x) ∂q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M*Real.exp M)
      (fun n => ((hc n).continuous.measurable.mul (hc n).continuous.measurable.exp).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · exact fun n => Filter.Eventually.of_forall fun x => by
        rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hB n x) (Real.exp_le_exp.mpr (hnorm n x)) (Real.exp_pos _).le (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun x => (ht x).mul ((Real.continuous_exp.tendsto _).comp (ht x))
  have hF : Tendsto (fun n => ∫ x, ‖fderiv ℝ (g n) x‖^2*Real.exp (g n x) ∂q) atTop
      (𝓝 (∫ x, ‖fderiv ℝ w x‖^2*Real.exp (w x) ∂q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (K:ℝ)^2*Real.exp M)
      (fun n => (((measurable_fderiv ℝ (g n)).norm.pow_const 2).mul
        (hc n).continuous.measurable.exp).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun n => Filter.Eventually.of_forall fun x => by
        rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _),
          Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hgD n x) 2)
          (Real.exp_le_exp.mpr (hnorm n x)) (Real.exp_pos _).le (sq_nonneg _)
    · exact hED.mono fun x hx => (hx.norm.pow 2).mul ((Real.continuous_exp.tendsto _).comp (ht x))
  have hwE : Integrable (fun x => Real.exp (w x)) q := by
    refine Integrable.of_bound w.continuous.measurable.exp.aestronglyMeasurable (Real.exp M)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((Real.le_norm_self _).trans (w.norm_coe_le_norm x))
  have hz : (∫ x, Real.exp (w x) ∂q) ≠ 0 := (integral_exp_pos hwE).ne'
  have hR : ∀ n, exponentialTestInequality q h (g n) := fun n =>
    let ⟨A,hA'⟩ := hA n
    hLSI (g n) M K A (hB n) (hc n) (hL n) hA'
  exact le_of_tendsto_of_tendsto (hP.sub (hE.mul (hE.log hz))) (hF.const_mul (1/(2*h)))
    (Filter.Eventually.of_forall hR)

end
end ColdStartV13.LipschitzLSIExtension
