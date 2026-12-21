import ColdStartV13.V0903TimeCompactFlux
import ColdStartV13.VisitTerminalBetaWeakLogCutoff

namespace ColdStartV13.V0903TimeWeakSource
open Real Filter Set MeasureTheory
open ClockWeightedDivergence (divergence)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Weak old-source derivative for noncompact tests of the physical tape.
Taking the expanding compact cutoff *before* pulling back its observed
test avoids any assumptions about growth of the derivative of the true
full-tree velocity at infinity. -/
theorem actual (m : Measure E) [m.IsAddHaarMeasure] (f : ℝ→E→ℝ) (j : E→ℝ) (V : E→E) (s : ℝ)
    (hf : ContDiff ℝ 1 (f s)) (hV : ContDiff ℝ 1 V) (pos : ∀x,0<f s x)
    (dj : ∀x,HasDerivAt (fun t=>f t x) (j x) s) (mj : Measurable j)
    (eq : ∀x,HasDerivAt (fun t=>log (f t x)) (-divergence V x-fderiv ℝ (log ∘ f s) x (V x)) s)
    (φ : E→ℝ) (hφ : ContDiff ℝ 2 φ)
    (hA : Integrable (fun x=>φ x*j x) m) (hB : Integrable (fun x=>f s x*fderiv ℝ φ x (V x)) m)
    (hU : Integrable (fun x=>‖f s x‖*(‖φ x‖*‖V x‖)) m) :
    (∫x,φ x*j x ∂m)=(∫x,f s x*fderiv ℝ φ x (V x) ∂m) := by
  have rate (x) : j x=f s x*(-divergence V x-fderiv ℝ (log ∘ f s) x (V x)) := by
    have h := ((dj x).log (pos x).ne').unique (eq x)
    simpa only [mul_comm] using (div_eq_iff (pos x).ne').mp h
  exact VisitTerminalBetaWeakLogCutoff.actual m (f s) j φ V hf.continuous.measurable mj
    hV.continuous.stronglyMeasurable hφ (fun g hg compact=>V0903TimeCompactFlux.compact m _ j V hf hV pos rate g
      (hg.of_le (by norm_num)) compact) hA hB hU

end
end ColdStartV13.V0903TimeWeakSource
#assert_standard_axioms ColdStartV13.V0903TimeWeakSource.actual
