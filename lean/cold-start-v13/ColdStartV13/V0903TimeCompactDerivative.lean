import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903TimeCompactDerivative
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- The derivative of the genuine entropy difference (not an arbitrary
representative of a flux) is Borel-measurable. Local bounds on the
actual signed Haar flux therefore suffice for compact-time integration,
even when differentiability of this flux is unavailable. -/
theorem integrable (D K:ℝ→ℝ) {a b:ℝ} (ab:a≤b)
    (d:∀s∈Icc a b,HasDerivAt D (K s) s)
    (h:∀s∈Icc a b,∃C:ℝ,∀ᶠt in 𝓝 s,‖K t‖≤C) :
    ContinuousOn D (Icc a b) ∧ IntervalIntegrable (deriv D) volume a b := by
  refine ⟨fun s hs=>(d s hs).continuousAt.continuousWithinAt,?_⟩
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le ab).2
  apply LocallyIntegrableOn.integrableOn_isCompact _ isCompact_Icc
  intro s hs
  obtain ⟨C,hC⟩:=h s hs
  obtain ⟨δ,hδ,bound⟩:=Metric.mem_nhds_iff.mp hC
  let U:=Metric.ball s δ∩Icc a b
  refine ⟨U,(by simpa only [U,inter_comm] using inter_mem_nhdsWithin (Icc a b) (Metric.ball_mem_nhds s hδ)),?_⟩
  apply Measure.integrableOn_of_bounded
    ((measure_mono (show U⊆Icc a b from inter_subset_right)).trans_lt isCompact_Icc.measure_lt_top).ne
    (aestronglyMeasurable_deriv D volume) (M:=C)
  apply (ae_restrict_iff' (Metric.isOpen_ball.measurableSet.inter measurableSet_Icc)).2
  exact ae_of_all _ (fun t ht=>by rw [(d t ht.2).deriv];exact bound ht.1)
end
end ColdStartV13.V0903TimeCompactDerivative
#assert_standard_axioms ColdStartV13.V0903TimeCompactDerivative.integrable
