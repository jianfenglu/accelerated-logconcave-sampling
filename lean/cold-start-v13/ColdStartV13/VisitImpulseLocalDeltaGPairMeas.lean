import ColdStartV13.VisitImpulseLocalDeltaGMeas
import ColdStartV13.VisitImpulseLocalIntegratedAgainst

/-! Exactly the physical local clock test at every original W/G tape,
using the typed generic jointly measurable interval pairing. -/
namespace ColdStartV13.VisitImpulseLocalDeltaGMeas
open Set MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitImpulseLocalLeadingClock
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "T"=>ℝ×(E×Z)

def flowDelta (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (b:T×Z):E :=
  delta C hr hr1 b.1.2.1 true b.1.1 b.1.2.2 b.2

theorem flowDelta_meas (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    Measurable (flowDelta C hr hr1) :=
  (delta_cont C hr hr1).measurable

def args {A:Type*} (X:A→E×Z) (J:A→Z) (q:A×ℝ):T×Z :=
  ((q.2,X q.1),J q.1)

theorem args_meas {A:Type*} [MeasurableSpace A] (X:A→E×Z) (J:A→Z)
    (hX:Measurable X) (hJ:Measurable J) : Measurable (args X J) :=
  (measurable_snd.prodMk (hX.comp measurable_fst)).prodMk (hJ.comp measurable_fst)

def rawPair {A:Type*} (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (X:A→E×Z) (S:A→E) (J:A→Z) (q:A):ℝ:=
  VisitImpulseLocalIntegratedAgainst.value (flowDelta C hr hr1 ∘ args X J) S q

theorem paired_meas {A:Type*} [MeasurableSpace A] (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (X:A→E×Z) (S:A→E) (J:A→Z) (hX:Measurable X) (hS:Measurable S) (hJ:Measurable J):
    Measurable (rawPair C hr hr1 X S J) :=
  VisitImpulseLocalIntegratedAgainst.meas _ ((flowDelta_meas C hr hr1).comp (args_meas X J hX hJ)) S hS

end
end ColdStartV13.VisitImpulseLocalDeltaGMeas
#print axioms ColdStartV13.VisitImpulseLocalDeltaGMeas.flowDelta_meas
#print axioms ColdStartV13.VisitImpulseLocalDeltaGMeas.paired_meas
