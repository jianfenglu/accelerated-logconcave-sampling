import ColdStartV13.VisitImpulseLocalNativeSignedBorelBase
import ColdStartV13.VisitImpulseLocalNativeCurrentBorel
import ColdStartV13.VisitImpulseLocalNativeObservedComposition

/-! Typed coordinate renderer for the true ancestral center and W/G on
the same full native tape. Render source controls first; signed values
and physical squared tests subsequently use exactly these controls. -/
namespace ColdStartV13.VisitImpulseLocalNativeRenderState
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitImpulseLocalNativeSignedBorel
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

def chart (C:Data d) (i:Root C.p) (a:Prefix C.p C.H) (q:E×Tape C):E×Z :=
  (center C.frame q.1 i.val (List.ofFn a.2) q.2,VisitImpulseFullArrayPair.pair (d:=d) (nodeSlot C i a) q.2)

theorem chart_cont (C:Data d) (i:Root C.p) (a:Prefix C.p C.H):
    Continuous (chart C i a):=by
  let X:E×Tape C→E:=fun q=>center C.frame q.1 i.val (List.ofFn a.2) q.2
  let W:Tape C→L[ℝ]Z:=pairLin (d:=d) (nodeSlot C i a)
  have hX:Continuous X:=center_joint C i a
  have hW:Continuous (fun q:E×Tape C=>W q.2):=W.continuous.comp continuous_snd
  exact hX.prodMk hW

variable {T:Type*} [MeasurableSpace T]

def phase (C:Data d) (i:Root C.p) (a:Prefix C.p C.H) (x:T→E) (q:T×Tape C):E×Z :=
  chart C i a (x q.1,q.2)

theorem phase_meas (C:Data d) (i:Root C.p) (a:Prefix C.p C.H) (x:T→E) (hx:Measurable x):
    Measurable (phase C i a x):=by
  let Y:T×Tape C→E×Tape C:=fun q=>(x q.1,q.2)
  have hY:Measurable Y:=(hx.comp measurable_fst).prodMk measurable_snd
  exact (chart_cont C i a).measurable.comp hY

def score (C:Data d) (K:Kernel T E) (g β:T→ℝ) (e:T→Fin (Total C.p C.H+1)→ℝ) (q:T×Tape C):E :=
  g q.1 • z (K q.1) (β q.1) (normalizedRead (β q.1) (e q.1) q.2)

theorem score_meas (C:Data d) (K:Kernel T E) [IsMarkovKernel K] (g β:T→ℝ)
    (hg:Measurable g) (hb:Measurable β) (hβ:∀t,(β t)^2<1)
    (e:T→Fin (Total C.p C.H+1)→ℝ) (he:∀j,Measurable (fun t=>e t j)):
    Measurable (score C K g β e):=score_joint K g β hg hb hβ e he

def current (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (X:T×Tape C→E×Z) (S:T×Tape C→E) (q:T×Tape C):Z :=
  velocity C (X q).1 hr hr1 (X q).2-skewScore C hr hr1 (X q).1 (X q).2 (S q)

theorem current_meas {A:Type*} [MeasurableSpace A] (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (X:A→E×Z) (hX:Measurable X) (S:A→E) (hS:Measurable S):
    Measurable (fun q:A=>velocity C (X q).1 hr hr1 (X q).2-skewScore C hr hr1 (X q).1 (X q).2 (S q)):=by
  let J:(E×Z)×E→Z:=fun q=>velocity C q.1.1 hr hr1 q.1.2-skewScore C hr hr1 q.1.1 q.1.2 q.2
  have hJ:Continuous J:=current_cont C hr hr1
  let Q:A→(E×Z)×E:=fun q=>(X q,S q)
  have hQ:Measurable Q:=hX.prodMk hS
  change Measurable (J ∘ Q)
  exact hJ.measurable.comp hQ

end
end ColdStartV13.VisitImpulseLocalNativeRenderState
#print axioms ColdStartV13.VisitImpulseLocalNativeRenderState.chart_cont
#print axioms ColdStartV13.VisitImpulseLocalNativeRenderState.phase_meas
#print axioms ColdStartV13.VisitImpulseLocalNativeRenderState.score_meas
#print axioms ColdStartV13.VisitImpulseLocalNativeRenderState.current_meas
