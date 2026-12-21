import ColdStartV13.VisitImpulseLocalClockNativePointPrice
import ColdStartV13.VisitImpulseLocalFixedClockAvg
import ColdStartV13.VisitImpulseLocalClockOmegaJoint

/-! Separate measurable original physical costs at a fixed local clock.
The weight averages use the original prefix/output rows, not a
reconstructed or measurably completed endpoint energy. -/
namespace ColdStartV13.VisitImpulseLocalClockOmegaSlices
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitTerminalNativeFubini
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitImpulseLocalClockNativeParameters
open ColdStartV13.VisitImpulseLocalClockOmegaJoint
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "H"=>(ℝ×E)×ℝ

theorem end_meas (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (t:ℝ):
    Measurable (fun h:H=>deltaSq C Λ i a ζ (clip (1/16) h.1.1) h.1.2 (max 10 h.2) t) ∧
    Measurable (fun h:H=>residualSq C Λ i a ζ (clip (1/16) h.1.1) h.1.2 (max 10 h.2) t) :=by
  let P:H→H×ℝ:=fun h=>(h,t)
  have hP:Measurable P:=measurable_id.prodMk measurable_const
  let D:H×ℝ→ℝ≥0∞:=fun q=>deltaSq C Λ i a ζ (clip (1/16) q.1.1.1) q.1.1.2 (max 10 q.1.2) q.2
  let S:H×ℝ→ℝ≥0∞:=fun q=>residualSq C Λ i a ζ (clip (1/16) q.1.1.1) q.1.1.2 (max 10 q.1.2) q.2
  have hD:Measurable D:=(joint_meas C Λ i a ζ).2.1
  have hS:Measurable S:=(joint_meas C Λ i a ζ).2.2
  change Measurable (D ∘ P) ∧ Measurable (S ∘ P)
  exact ⟨hD.comp hP,hS.comp hP⟩

theorem row_budget (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (ν:Measure E) [IsProbabilityMeasure ν] (hKL:klDiv Λ (ν.prod (stdGaussian E))≠⊤)
    (step:ℕ) (Ipos:ℝ≥0∞) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (ζ:Reduction C.p C.H) (j:Discrete C.p C.H):
    let F:=fun s x p=>rowCost C t u (Λ.condKernel x) x ζ (clip (1/16) s) p (some j)
    (∫⁻h:H,F h.1.1 h.1.2 (max 10 h.2) ∂Ω C step Λ)≤bill C step Λ ν Ipos :=by
  intro F
  have hF:Measurable (fun h:H=>F h.1.1 h.1.2 (max 10 h.2)):=
    rendered_initial C ht u Λ (fun h:H=>h.1.2) measurable_fst.snd ζ
      (fun h:H=>h.1.1) Prod.snd measurable_fst.fst measurable_snd (some j)
  rw [VisitImpulseLocalClockOmegaJoint.value C step Λ F hF]
  have hb:=VisitImpulseLocalFixedClockAvg.actual C step ht u Λ ν hKL Ipos ζ F 1
    (fun s hs x p _=>by
      simpa only [F,clip_eq hs,ENNReal.ofReal_one,one_mul] using
        VisitImpulseLocalInputTableBill.row_le_bill C t u (Λ.condKernel x) x ζ s p j)
  simpa only [ENNReal.ofReal_one,one_mul] using hb

end
end ColdStartV13.VisitImpulseLocalClockOmegaSlices
#print axioms ColdStartV13.VisitImpulseLocalClockOmegaSlices.end_meas
#print axioms ColdStartV13.VisitImpulseLocalClockOmegaSlices.row_budget
