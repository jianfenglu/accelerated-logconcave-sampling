import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectLeadingRawId
import ColdStartV13.V0808DirectUnweightNative

/-! The unweighted native Hessian diagonal on the true shared window is controlled
by 32 times its exact length-weighted manuscript bill, uniformly in history. -/
namespace ColdStartV13.V0808DirectUnweightedCore
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.V0808DirectNativeKernel (s)
open ColdStartV13.V0808DirectNativeWindow (Shared Tape)
open ColdStartV13.V0808DirectLeadingReadFields (reads reads_meas cost)
open ColdStartV13.V0808DirectLeadingWindow (written)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.VisitTerminalCharts (clip)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)

def ray (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (y : Tape C) : ℝ≥0∞ := V0808InitialHEBRootStarTable.star C (clip (1/2) y.1.1) (reads C Λ ζ y)

set_option maxHeartbeats 700000 in
theorem ray_meas (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) : Measurable (ray C Λ ζ) := by
  let R : Tape C→ℝ×Q := fun a=>(a.1.1,reads C Λ ζ a)
  let V : ℝ×Q→ℝ≥0∞ := fun w=>V0808InitialHEBRootStarTable.star C (clip (1/2) w.1) w.2
  have hT : Measurable (fun a : Tape C=>a.1.1) := measurable_fst.fst
  have hR : Measurable R := hT.prodMk (reads_meas C Λ ζ)
  have hV : Measurable V := (V0808DirectStarMeas.actual C).measurable
  change Measurable (V ∘ R)
  exact hV.comp hR

set_option maxHeartbeats 700000 in
theorem actual (C : Data d) (step : ℕ) (u : C.ClockChoice) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ : Reduction C.p C.H)
    (M : Measure (Tape C)) (hM : Shared C step Λ ζ M) :
    Measurable (ray C Λ ζ) ∧ (∫⁻y,ray C Λ ζ y ∂M)≤32*written C step u Λ ζ := by
  have hm := ray_meas C Λ ζ
  have hU := V0808DirectUnweightNative.actual C step Λ ζ M hM (ray C Λ ζ) hm
  have hBill := V0808DirectLeadingRawId.actual C step u Λ ν hKL ζ M hM
  have hW : (fun y : Tape C=>ENNReal.ofReal (s y.1.2)*ray C Λ ζ y)=cost C Λ ζ := by
    funext y
    rfl
  rw [hW,hBill] at hU
  exact ⟨hm,hU⟩

end
end ColdStartV13.V0808DirectUnweightedCore
#assert_standard_axioms ColdStartV13.V0808DirectUnweightedCore.ray_meas
#print axioms ColdStartV13.V0808DirectUnweightedCore.ray_meas
#assert_standard_axioms ColdStartV13.V0808DirectUnweightedCore.actual
#print axioms ColdStartV13.V0808DirectUnweightedCore.actual
