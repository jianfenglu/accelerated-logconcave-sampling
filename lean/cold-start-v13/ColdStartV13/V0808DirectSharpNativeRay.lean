import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectTapeFields
import ColdStartV13.V0808DirectBilinearCts
import ColdStartV13.V0808DirectLeadingWindow
import ColdStartV13.V0808DirectUnweightedCore

/-! The genuine unweighted curvature cost and its precise sampled-length
payment on the very same time/length/precision/raw-array measure as perturbation. -/
namespace ColdStartV13.V0808DirectSharpNativeRay
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.V0808DirectNativeWindow (Shared Tape)
open ColdStartV13.V0808DirectNativeKernel (Param s β e x)
open ColdStartV13.V0808DirectPhysicalBorel (clipClock TestParam)
open ColdStartV13.V0808DirectTapeFields (render render_meas)
open ColdStartV13.V0808DirectLeadingWindow (written raw)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.VisitTerminalCharts (clip clip_eq)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)
local notation "Q" => X×(X×X)

def inputs (q : TestParam d) : ℝ×Q := (q.1,(q.2.1.2,q.2.2))
theorem inputs_cont : Continuous (inputs (d:=d)) :=
  continuous_fst.prodMk (continuous_snd.fst.snd.prodMk continuous_snd.snd)
def unweighted (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (y : Tape C) : ℝ≥0∞ :=
  let q := inputs (render C Λ ζ y)
  star C (clip (1/2) q.1) q.2

theorem actual (C : Data d) (step : ℕ) (u : C.ClockChoice) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ : Reduction C.p C.H)
    (M : Measure (Tape C)) (hM : Shared C step Λ ζ M) :
    let F := unweighted C Λ ζ
    let B := written C step u Λ ζ
    B≠⊤ ∧ Measurable F ∧ (∫⁻ y,ENNReal.ofReal (s y.1.2)*F y ∂M)=B ∧ (∫⁻ y,F y ∂M)≤32*B := by
  intro F B
  have hBill := V0808DirectLeadingRawId.actual C step u Λ ν hKL ζ M hM
  have hFin := (V0808DirectLeadingWindow.actual C step u Λ ν hKL ζ).2
  obtain ⟨hm,hBound⟩ := V0808DirectUnweightedCore.actual C step u Λ ν hKL ζ M hM
  have he : F=V0808DirectUnweightedCore.ray C Λ ζ := by
    funext y
    have hslot : ((0:Fin (Total C.p C.H)).castSucc : Fin (Total C.p C.H+1))=0 := Fin.ext (by simp)
    simp only [F,unweighted,inputs,render,V0808DirectUnweightedCore.ray,V0808DirectLeadingReadFields.reads,hslot]
  rw [he]
  exact ⟨hFin,hm,hBill,hBound⟩

end
end ColdStartV13.V0808DirectSharpNativeRay
#assert_standard_axioms ColdStartV13.V0808DirectSharpNativeRay.actual
#print axioms ColdStartV13.V0808DirectSharpNativeRay.actual
