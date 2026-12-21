import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainNativeTangents

/-! Column arithmetic used by the chronological Borel readers. No paid fields are imported. -/
namespace ColdStartV13.V0808GainChronologicalJointPayBorel
open Set MeasureTheory
open scoped BigOperators
noncomputable section
variable {T : Type*} [MeasurableSpace T]
open VisitCoefficientPhysicalPath (retained tangent mass dot)
open ClockScheduledRetainedColumn (Reduction Total bare)
open VisitSparePhysical (precisionGain)
open V0808GainNativeTangents (compactPath db)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryTreeRestriction (select)
open VisitTerminalCharts (clip clip_meas)
open V0808UniformGainColumn (uniformRetained uniformDirection)

theorem column_meas {p h : ℕ} {T : Type*} [MeasurableSpace T]
    (q : T→ℝ) (mq : Measurable q) (a w : T→Fin (Total p (h+1))→ℝ)
    (ma : ∀i,Measurable (fun t=>a t i)) (mw : ∀i,Measurable (fun t=>w t i)) :
    (∀i,Measurable (fun t=>compactPath (h:=h) (q t) (fun _=>a t) 0 i)) ∧
    (∀i,Measurable (fun t=>db (q t) (tangent (precisionGain (q t)) (a t) (w t)) i)) := by
  have mβ : Measurable (fun t=>precisionGain (q t)) := by
    unfold precisionGain
    fun_prop
  have mρ : Measurable (fun t=>Real.sqrt ((precisionGain (q t))^2-mass (a t))) := by
    unfold mass
    exact ((mβ.pow_const 2).sub (Finset.measurable_sum _ (fun i _=>(ma i).pow_const 2))).sqrt
  have mDot : Measurable (fun t=>dot (a t) (w t)) := by
    unfold dot
    exact Finset.measurable_sum _ (fun i _=>(ma i).mul (mw i))
  have mFull (i : Fin (Total p (h+1)+1)) :
      Measurable (fun t=>VisitCoefficientPhysicalPath.full (precisionGain (q t)) (a t) i) := by
    refine Fin.lastCases ?_ (fun i=>?_) i
    · simpa only [VisitCoefficientPhysicalPath.full,Fin.lastCases_last] using mρ
    · simpa only [VisitCoefficientPhysicalPath.full,Fin.lastCases_castSucc] using ma i
  have mTan (i : Fin (Total p (h+1)+1)) :
      Measurable (fun t=>tangent (precisionGain (q t)) (a t) (w t) i) := by
    refine Fin.lastCases ?_ (fun i=>?_) i
    · have mm : Measurable (fun t : T=>-dot (a t) (w t) / √((precisionGain (q t))^2-mass (a t))) :=
        measurable_div.comp ((measurable_neg.comp mDot).prodMk mρ)
      simpa only [tangent,Fin.lastCases_last] using mm
    · simpa only [tangent,Fin.lastCases_castSucc] using mw i
  exact ⟨fun i=>(mFull (select i)).div mβ,fun i=>(mTan (select i)).div mβ⟩

/-- Genuine uniformly scaled direction, with arbitrary jointly
measurable length, precision and angular coordinates. -/
theorem uniform_columns {p h : ℕ} (ζ : Reduction p (h+1))
    (s δ q : T→ℝ) (ms : Measurable s) (mδ : Measurable δ) (mq : Measurable q) :
    let a := fun x=>uniformRetained ζ (s x) (δ x)
    let w := fun x=>uniformDirection ζ (s x)
    (∀i,Measurable (fun x=>compactPath (h:=h) (q x) (fun _=>a x) 0 i)) ∧
    (∀i,Measurable (fun x=>db (q x) (tangent (precisionGain (q x)) (a x) (w x)) i)) := by
  intro a w
  have mW (i : Fin (Total p (h+1))) : Measurable (fun x=>w x i) := by
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [w,uniformDirection,Fin.cases_zero] using
        (measurable_const : Measurable (fun _ : T=>(0:ℝ)))
    · refine Fin.addCases (fun j=>?_) (fun j=>?_) j
      · simpa only [w,uniformDirection,Fin.cases_succ,Fin.addCases_left] using
          ms.mul_const (ClockScheduledRetainedColumn.reduced p (h+1) ζ j)
      · simpa only [w,uniformDirection,Fin.cases_succ,Fin.addCases_right] using
          (measurable_const : Measurable (fun _ : T=>(0:ℝ)))
  have mA (i : Fin (Total p (h+1))) : Measurable (fun x=>a x i) := by
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [a,uniformRetained,Fin.cases_zero] using ms
    · have mm : Measurable (fun x : T=>δ x * w x j.succ) :=
        measurable_mul.comp (mδ.prodMk (mW j.succ))
      simpa only [a,w,uniformRetained,Fin.cases_succ] using mm
  exact column_meas q mq a w mA mW


end
end ColdStartV13.V0808GainChronologicalJointPayBorel
#assert_standard_axioms ColdStartV13.V0808GainChronologicalJointPayBorel.column_meas
#assert_standard_axioms ColdStartV13.V0808GainChronologicalJointPayBorel.uniform_columns
