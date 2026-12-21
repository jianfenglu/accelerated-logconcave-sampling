import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitGainTimePhysicalGainChart

/-! Physical gain and clock shared by the initial and scheduled rows.
The declarations keep their original names, so the initial constructor
and its separate derivative inputs are not required to use this clock. -/
namespace ColdStartV13.V0808InitialSideFrame
open Set MeasureTheory Real
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitGainTimePhysicalGainChart (speed)
noncomputable section
/-- Extend only below the least admitted precision. The extension leaves
the true numerical gain and its window derivative unchanged at 10. -/
def gain (c p:ℝ) := absoluteGain c (max 10 p)

theorem chart {c a v:ℝ} (hc:0≤c) (h1:c≤1/128) (ha:10≤a) (hv:v∈Icc (a+2) (a+3)) :
    VisitGeneralGainMatrix.Chart (gain c) (speed c) a v (1/8) (1/2) := by
  have w := VisitGainTimePhysicalGainChart.actual hc h1 ha hv
  have eq (p:ℝ) (h:p∈Icc a v) : gain c p=absoluteGain c p := by rw [gain,max_eq_right (ha.trans h.1)]
  refine ⟨⟨w.start,w.gap,w.rate,fun p hp=>by rw [eq p hp];exact w.positive p hp,?_,w.lower⟩,
    w.measurable.comp (measurable_const.max measurable_id),w.positiveNoise,?_⟩
  · intro p hp
    exact (w.derivative p hp).congr_of_mem (fun u hu=>congrArg Real.log (eq u hu)) hp
  · intro p hp
    rw [eq p hp]
    exact w.noise p hp

theorem lower_gain {c:ℝ} (hc:0≤c) (h1:c≤1/128) (v p:ℝ) :
    Real.exp (-time (gain c) v p)*gain c v = absoluteGain c (max 10 p) := by
  have pos (s:ℝ) : 0<gain c s := by
    exact (by norm_num : (0:ℝ)<1/2).trans_le
      (VisitSparePrecisionSpeed.spare_observation_bounds hc h1 (le_max_left 10 s)).1.1
  rw [time,neg_sub,Real.exp_sub,Real.exp_log (pos p),Real.exp_log (pos v),
    div_mul_cancel₀ _ (pos v).ne']
  rfl

end
end ColdStartV13.V0808InitialSideFrame
#assert_standard_axioms ColdStartV13.V0808InitialSideFrame.chart
#assert_standard_axioms ColdStartV13.V0808InitialSideFrame.lower_gain
