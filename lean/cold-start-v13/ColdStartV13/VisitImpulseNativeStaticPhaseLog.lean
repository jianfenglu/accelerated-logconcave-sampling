import ColdStartV13.VisitImpulseNativeTrueAvClock
import ColdStartV13.VisitImpulseNativePhaseMoment

namespace ColdStartV13.VisitImpulseNativeStaticPhaseLog
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitImpulseNativeTrueAvRead ColdStartV13.VisitImpulseNativePhaseSource
open ColdStartV13.VisitImpulsePhysicalFibreDefect ColdStartV13.ExponentialSquareMoment
noncomputable section

variable {d : ℕ}
local notation "X" => Space d

def logAt (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) (t : ℝ)
    (z : X×ArraySpace (Total C.p C.H+1) d) : ℝ :=
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  defect C.frame hr.1 hr.2 t (physicalRead C i a z)

/-- The signed log defect has a genuine L¹ continuation under the full
fixed-length and fixed-p law.  This follows from the proved joint
physical centre/W/G L², not from a uniform conditional KL bound. -/
theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hΛ : HasMoment Λ) (β : ℝ) (e : Fin (Total C.p C.H+1)→ℝ)
    (i : Root C.p) (a : Prefix C.p C.H) {b : ℝ} (hb : b∈Icc (0:ℝ) 1) :
    Integrable (logAt C i a b) (phase Λ β e) ∧
    (∫ z,logAt C i a b z ∂phase Λ β e)=
      ∫ x,∫ y,logAt C i a b (x,y)
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst := by
  let R := physicalRead C i a
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  let P := phase Λ β e
  let : IsProbabilityMeasure P := by unfold P phase; infer_instance
  have hR : Measurable R := by
    obtain ⟨_,h⟩ := physicalRead_lip C i a
    exact h.continuous.measurable
  have h₂ : MemLp R 2 P :=
    VisitImpulseNativePhaseMoment.read_second C Λ hΛ β e i.val (List.ofFn a.2) (nodeSlot C i a)
  let J := fun z : ℝ×(X×(X×X))=>defect C.frame hr.1 hr.2 z.1 z.2
  let k := fun z : ℝ×(X×(X×X))=>deriv (fun u=>J (u,z.2)) z.1
  have hJ : Measurable J := VisitImpulseNativeClockJointMeas.full C hr.1 hr.2
  obtain ⟨_,hd,N,hN,hB⟩ := VisitImpulseNativePhaseRateL1.port C hr.1 hr.2
  have h₀ : ∀ z,J (0,z)=0 := VisitImpulseNativePhaseRateL1.zero C hr.1 hr.2
  obtain ⟨hj,hderiv,hz,D,hD,hD₀,hDom⟩ :=
    VisitImpulseClockEnvelopeTransport.actual P R hR h₂ J k hJ hd h₀ N hN hB
  have hL₁ : Integrable (logAt C i a b) P :=
    (VisitImpulseClockFiniteMeanFTC.endpoint P (Function.uncurry (logAt C i a))
      (fun z=>k (z.1,R z.2)) hj hderiv D hD hD₀ hDom hz hb).1
  exact ⟨hL₁,phase_integral Λ β e (logAt C i a b) hL₁⟩

end
end ColdStartV13.VisitImpulseNativeStaticPhaseLog
#print axioms ColdStartV13.VisitImpulseNativeStaticPhaseLog.actual
