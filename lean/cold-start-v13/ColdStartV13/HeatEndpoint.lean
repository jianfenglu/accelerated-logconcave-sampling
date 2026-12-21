import ColdStartV13.HeatTail
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import ColdStartV13.Reuse.TauCeti.EntropyLowerSemicontinuous

/-!
# Canonical relative entropy at the zero-variance heat endpoint

The actual Gaussian-addition law is weakly continuous in its variance parameter.
A common Gaussian kernel cannot increase relative entropy, while joint weak lower
semicontinuity supplies the opposite inequality in the limit as the variance tends
to zero. This establishes the endpoint without densities, moments, or any finiteness
assumption on the original extended-valued KL.
-/

namespace ColdStartV13.HeatEndpoint

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology
open ColdStartV13.HeatTail ColdStartV13.TauCetiPort
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
theorem heatLaw_zero (p : Measure E) : heatLaw p 0 = p := by
  simp [heatLaw]

theorem isProbabilityMeasure_heatLaw (p : Measure E) [IsProbabilityMeasure p] (v : ℝ) :
    IsProbabilityMeasure (heatLaw p v) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

def heatProbability (p : Measure E) [IsProbabilityMeasure p] (v : ℝ) :
    ProbabilityMeasure E :=
  ⟨heatLaw p v, isProbabilityMeasure_heatLaw p v⟩

/-- Weak continuity of the actual Gaussian observation, by bounded test functions
under the fixed probability law of the independent source and noise. -/
theorem continuous_heatProbability (p : Measure E) [IsProbabilityMeasure p] :
    Continuous (heatProbability p) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  rw [continuous_iff_continuousAt]
  intro v
  have hm (u : ℝ) : Measurable (fun z : E × E => z.1 + Real.sqrt u • z.2) := by fun_prop
  have hmap (u : ℝ) :
      ∫ x, f x ∂(heatProbability p u : Measure E) =
        ∫ z : E × E, f (z.1 + Real.sqrt u • z.2) ∂(p.prod (stdGaussian E)) := by
    exact integral_map (hm u).aemeasurable f.continuous.aestronglyMeasurable
  change Tendsto (fun u : ℝ => ∫ x, f x ∂(heatProbability p u : Measure E)) (𝓝 v)
    (𝓝 (∫ x, f x ∂(heatProbability p v : Measure E)))
  simp only [hmap]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖) ?_ ?_
    (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun u => (f.continuous.measurable.comp (hm u)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => f.norm_coe_le_norm _
  · exact Filter.Eventually.of_forall fun z =>
      (show Continuous (fun u : ℝ => f (z.1 + Real.sqrt u • z.2)) by fun_prop).tendsto v

/-- Common-noise data processing for the same Gaussian observation used by
the positive-time identity. -/
theorem heatLaw_klDiv_le (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (v : ℝ) : klDiv (heatLaw p v) (heatLaw q v) ≤ klDiv p q := by
  have h := klDiv_map_le (p.prod (stdGaussian E)) (q.prod (stdGaussian E))
    (show Measurable (fun z : E × E => z.1 + Real.sqrt v • z.2) by fun_prop)
  change klDiv (heatLaw p v) (heatLaw q v) ≤ _ at h
  rwa [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left] at h

/-- Exact time-zero limit of the canonical extended-valued KL under the actual
Gaussian heat flow. This also covers initially singular or infinite-KL pairs. -/
theorem tendsto_heatLaw_klDiv_zero (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    Tendsto (fun v : ℝ => klDiv (heatLaw p v) (heatLaw q v)) (𝓝 0) (𝓝 (klDiv p q)) := by
  let h : ℝ → ProbabilityMeasure E × ProbabilityMeasure E :=
    fun v => (heatProbability p v, heatProbability q v)
  let K : ProbabilityMeasure E × ProbabilityMeasure E → ℝ≥0∞ :=
    fun z => klDiv (z.1 : Measure E) (z.2 : Measure E)
  have hh : Continuous h := (continuous_heatProbability p).prodMk (continuous_heatProbability q)
  have hK : LowerSemicontinuous K := lowerSemicontinuous_klDiv_probabilityMeasure
  have hKH : LowerSemicontinuous (K ∘ h) := hK.comp hh
  have hzero : (K ∘ h) 0 = klDiv p q := by simp [K, h, heatProbability, heatLaw_zero]
  rw [tendsto_order]
  constructor
  · intro a ha
    have ha' : a < (K ∘ h) 0 := hzero ▸ ha
    exact hKH 0 a ha'
  · intro b hb
    exact Filter.Eventually.of_forall fun v => (heatLaw_klDiv_le p q v).trans_lt hb

/-- The same limit phrased as positive heat time decreasing to zero. -/
theorem tendsto_heatLaw_klDiv_right_zero (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    Tendsto (fun v : ℝ => klDiv (heatLaw p v) (heatLaw q v)) (𝓝[>] 0) (𝓝 (klDiv p q)) :=
  (tendsto_heatLaw_klDiv_zero p q).mono_left nhdsWithin_le_nhds

/-- The real-valued continuous endpoint used by v13 for its finite
relative-entropy drop. -/
theorem continuousAt_heatLaw_klDiv_toReal_zero (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] (h : klDiv p q ≠ ∞) :
    ContinuousAt (fun v : ℝ => (klDiv (heatLaw p v) (heatLaw q v)).toReal) 0 := by
  have ht := (ENNReal.tendsto_toReal h).comp (tendsto_heatLaw_klDiv_zero p q)
  simpa [ContinuousAt, heatLaw_zero, Function.comp_def] using ht

/-- The exact relative Fisher information along the actual Gaussian heat laws. -/
def relativeFisher (p q : Measure E) (v : ℝ) : ℝ :=
  ∫ y, ‖fderiv ℝ (RelativeDeBruijn.logRatio (HeatEquation.density p v)
    (HeatEquation.density q v)) y‖^2 ∂(heatLaw p v)

/-- Integrated relative de Bruijn from the true time-zero law. The Fisher term
is automatically integrable on the finite interval: it is twice the nonnegative
derivative of minus relative entropy, which is continuous at both endpoints.
The value assigned to the integrand at zero is immaterial. -/
theorem gaussian_relative_deBruijn_integrated_zero (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 2 p) (hq : MemLp (fun x : E => x) 2 q)
    (hfin : klDiv p q ≠ ∞) {v : ℝ} (hv : 0 < v) :
    IntervalIntegrable (relativeFisher p q) volume 0 v ∧
      (klDiv p q).toReal - (klDiv (heatLaw p v) (heatLaw q v)).toReal =
        (∫ u in 0..v, relativeFisher p q u)/2 := by
  let g : ℝ → ℝ := fun u => -(klDiv (heatLaw p u) (heatLaw q u)).toReal
  have hderiv (u : ℝ) (hu : 0 < u) :
      HasDerivAt g (relativeFisher p q u/2) u := by
    have h := (gaussian_relative_deBruijn_law p q hp hq hu).2.neg
    change HasDerivAt g (-(-(relativeFisher p q u)/2)) u at h
    rwa [neg_div, neg_neg] at h
  have hc : ContinuousOn g (Icc 0 v) := by
    intro u hu
    rcases hu.1.eq_or_lt with h0 | hpos
    · subst u
      exact ((continuousAt_heatLaw_klDiv_toReal_zero p q hfin).neg).continuousWithinAt
    · exact (hderiv u hpos).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun u => relativeFisher p q u/2) volume 0 v := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g:=g)
    · rwa [uIcc_of_le hv.le]
    · simpa only [min_eq_left hv.le, max_eq_right hv.le] using fun u (hu : u ∈ Ioo 0 v) =>
        hderiv u hu.1
    · intro u _
      exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  have hc' : (∫ u in 0..v, relativeFisher p q u/2) = g v - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.le hc (fun u hu => hderiv u hu.1) hi
  refine ⟨?_, ?_⟩
  · convert hi.const_mul (2 : ℝ) using 1
    ext u
    ring
  · rw [intervalIntegral.integral_div] at hc'
    simpa [g, heatLaw_zero, sub_eq_add_neg, add_comm] using hc'.symm

end

end ColdStartV13.HeatEndpoint
