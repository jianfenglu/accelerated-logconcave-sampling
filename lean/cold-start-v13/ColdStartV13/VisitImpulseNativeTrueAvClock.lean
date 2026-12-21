import ColdStartV13.VisitImpulseNativeTrueAvRead
import ColdStartV13.VisitImpulseNativePhaseRateL1
import ColdStartV13.VisitImpulseClockEnvelopeTransport
import ColdStartV13.VisitImpulseClockFiniteMeanFTC

namespace ColdStartV13.VisitImpulseNativeTrueAvClock
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseNativeTrueAvSource
open ColdStartV13.VisitImpulseNativeTrueAvRead ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitImpulsePhysicalFibreDefect ColdStartV13.VisitImpulseClockMeasurable
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def logAt (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) (t : ℝ) (z : Param d × Raw C) : ℝ :=
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  defect C.frame hr.1 hr.2 t (render C i a z)

def rate (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) (t : ℝ) (z : Param d × Raw C) : ℝ :=
  deriv (fun s => logAt C i a s z) t

theorem envelope (C : Data d) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ)
    (step : ℕ) (ζ : Reduction C.p C.H) (i : Root C.p) (a : Prefix C.p C.H) :
    let j := Function.uncurry (logAt C i a)
    let k := Function.uncurry (rate C i a)
    let M := joint C step Λ ζ
    Measurable j ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, HasDerivAt (fun s => j (s,y)) (k (t,y)) t) ∧
      (∀ y,j (0,y) = 0) ∧
      ∃ D : Param d × Raw C → ℝ, Integrable D M ∧ (∀ y,0 ≤ D y) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖k (t,y)‖ ≤ D y) := by
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  let P : Measure (Param d × Raw C) := joint C step Λ ζ
  let R : Param d × Raw C → X × (X × X) := render C i a
  let j₀ := fun z : ℝ × (X × (X × X)) => defect C.frame hr.1 hr.2 z.1 z.2
  let k₀ := fun z : ℝ × (X × (X × X)) => deriv (fun t => j₀ (t,z.2)) z.1
  let : IsProbabilityMeasure P := joint_prob C step Λ ζ
  have hR : Measurable R := render_meas C i a
  have h₂ : MemLp R 2 P := VisitImpulseNativeTrueAvRead.actual C Λ hΛ step ζ i a
  have hj₀ : Measurable j₀ := VisitImpulseNativeClockJointMeas.full C hr.1 hr.2
  obtain ⟨_,hd,N,hN,hB⟩ := VisitImpulseNativePhaseRateL1.port C hr.1 hr.2
  have h₀ : ∀ z, j₀ (0,z)=0 := VisitImpulseNativePhaseRateL1.zero C hr.1 hr.2
  exact VisitImpulseClockEnvelopeTransport.actual P R hR h₂ j₀ k₀ hj₀ hd h₀ N hN hB

theorem rate_l1 (C : Data d) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ)
    (step : ℕ) (ζ : Reduction C.p C.H) (i : Root C.p) (a : Prefix C.p C.H)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Measurable (rate C i a t) ∧ Integrable (rate C i a t) (joint C step Λ ζ) := by
  obtain ⟨hj,hd,_hz,D,hD,_hD₀,hB⟩ := envelope C Λ hΛ step ζ i a
  let I := Icc (0 : ℝ) 1
  let w := (Prod.fst ⁻¹' I).indicator (Function.uncurry (rate C i a))
  have hW : Measurable w := VisitImpulseClockMeasurable.joint (Function.uncurry (logAt C i a))
    hj I measurableSet_Icc (Function.uncurry (rate C i a)) hd
  have hwt : Measurable (fun y : Param d × Raw C => w (t,y)) :=
    hW.comp (measurable_const.prodMk measurable_id)
  have he : (fun y : Param d × Raw C => w (t,y)) = rate C i a t := funext fun y =>
    Set.indicator_of_mem (show (t,y) ∈ (Prod.fst ⁻¹' I) from ht) _
  have hMeas : Measurable (rate C i a t) := he ▸ hwt
  exact ⟨hMeas,hD.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun y => hB t ht y)⟩

theorem endpoint (C : Data d) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ)
    (step : ℕ) (ζ : Reduction C.p C.H) (i : Root C.p) (a : Prefix C.p C.H)
    {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    Integrable (logAt C i a b) (joint C step Λ ζ) ∧
      (∫ y, logAt C i a b y ∂joint C step Λ ζ) =
        ∫ t in (0 : ℝ)..b, ∫ y, rate C i a t y ∂joint C step Λ ζ := by
  obtain ⟨hj,hd,hz,D,hD,hD₀,hB⟩ := envelope C Λ hΛ step ζ i a
  exact VisitImpulseClockFiniteMeanFTC.endpoint (joint C step Λ ζ)
    (Function.uncurry (logAt C i a)) (Function.uncurry (rate C i a)) hj hd D hD hD₀ hB hz hb

end
end ColdStartV13.VisitImpulseNativeTrueAvClock
#print axioms ColdStartV13.VisitImpulseNativeTrueAvClock.rate_l1
#print axioms ColdStartV13.VisitImpulseNativeTrueAvClock.endpoint
