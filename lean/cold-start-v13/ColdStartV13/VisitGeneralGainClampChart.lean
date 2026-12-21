import ColdStartV13.VisitGeneralGainMatrix
import ColdStartV13.VisitGeneralGainMeasurable
namespace ColdStartV13.VisitGeneralGainClampChart
open Set MeasureTheory Real
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitGeneralGainMatrix ColdStartV13.VisitGeneralGainMeasurable
noncomputable section
/-- An arbitrary gain specified only on the manuscript interval has a measurable
representative which agrees on the entire window and every chronological read. -/
theorem clamped_chart {gain speed : ℝ→ℝ} {a v m η : ℝ}
    (w : Window gain speed a v m) (hη : 0<η)
    (hNoise : ∀ p∈Icc a v, η/p≤1-(gain p)^2) :
    Chart (gainClamp gain a v) speed a v m η := by
  have wc := window_gainClamp w
  have hv : a≤v := by linarith [w.gap]
  have hp (p : ℝ) : 0<gainClamp gain a v p := w.positive _ ⟨le_max_left _ _, max_le hv (min_le_left _ _)⟩
  have ht := time_gainClamp w
  have hc : Continuous (gainClamp gain a v) := by
    have hh : (fun p => exp (log (gainClamp gain a v v)-time (gainClamp gain a v) v p)) = gainClamp gain a v := by
      funext p
      rw [time,sub_sub_cancel,exp_log (hp p)]
    exact hh ▸ (continuous_exp.comp (continuous_const.sub ht))
  refine ⟨wc,hc.measurable,hη,fun p h=>?_⟩
  rw [gainClamp_eq h]; exact hNoise p h
end
end ColdStartV13.VisitGeneralGainClampChart
#print axioms ColdStartV13.VisitGeneralGainClampChart.clamped_chart
