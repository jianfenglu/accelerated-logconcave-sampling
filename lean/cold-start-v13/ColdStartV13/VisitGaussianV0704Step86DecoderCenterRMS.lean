import ColdStartV13.VisitGaussianV0704Step83DecoderUniformCursor
import ColdStartV13.VisitGaussianV0704Step85DecoderExecutedMoments
import ColdStartV13.VisitGaussianV0704Step78IntegrateDecoderMomentum
import ColdStartV13.VisitGaussianV0704Step77DecoderZeroPath

open private ColdStartV13.VisitGaussianV0704Step78IntegrateDecoderMomentum.sq_eq
  from ColdStartV13.VisitGaussianV0704Step78IntegrateDecoderMomentum
namespace ColdStartV13.VisitGaussianV0704Step86DecoderCenterRMS
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeHistoryState (GenuineBank)
open ColdStartV13.VisitGaussianOffTreeReturnRMS (Priced)
open ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches (M)
open ColdStartV13.VisitGaussianV0704Step69TerminalDisplacement (displacement)
open ColdStartV13.VisitGaussianV0704Step70LiteralLeafPrice (grad grad_lip)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitGaussianInitialMismatch (rms)
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "Ω" => E×Realization d
local notation "γ" => stdGaussian E
local notation "μ" => Measure.prod γ (baseMeasure d)

abbrev path (C : Data d) : List (Clock C.p) := List.replicate (C.k/2-1) 0

def exactExec (C : Data d) (X : E) (t : ℕ) (g₁ g₂ : ℝ) (w : Ω) : E :=
  (toLp 2 (execAt C (grad C) (CNoise C w.1 t g₁ g₂ w.2)
      X (CRoot C w.1 t g₁ g₂ w.2) (firstRoot C.p) (path C)).row.center : E)

def exactCmp (C : Data d) (B : ClockBank d) (X : E) (t : ℕ) (g₁ g₂ : ℝ) (w : Ω) : E :=
  center (stateAt C B (CNoise C w.1 t g₁ g₂ w.2)
    X (CRoot C w.1 t g₁ g₂ w.2) (firstRoot C.p) (path C))

/-- Actual original first leaf versus actual comparison first leaf
after unconditioning. The selected path is deterministic, not a new
categorical output read; no extra final root draw is inserted. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) (cost : Priced.{0} C B 8)
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X : E) (t : ℕ) (g₁ g₂ : ℝ) :
    let e := Precision.ε₀ C.A C.k
    Integrable (fun w=>‖exactExec C X t g₁ g₂ w-exactCmp C B X t g₁ g₂ w‖^2) μ ∧
      (∫ w,‖exactExec C X t g₁ g₂ w-exactCmp C B X t g₁ g₂ w‖^2 ∂μ)≤
        (e^3*(1+‖X‖+2*Real.sqrt (d:ℝ)))^2 := by
  intro e
  let l := path C
  let i := firstRoot C.p
  have hlen : l.length=C.k/2-1 := List.length_replicate
  have hl : l.length<C.k/2 := by have := C.k16;omega
  have hi : i∈rootIndices C.p := by
    simp only [rootIndices,List.mem_filter,List.mem_finRange,decide_eq_true_eq,true_and]
    exact firstRoot_interior C.p1
  let D := fun w : Ω=>exactExec C X t g₁ g₂ w-exactCmp C B X t g₁ g₂ w
  have hExec := (VisitGaussianV0704Step85DecoderExecutedMoments.leaf C (grad C)
    (grad_lip C) X t g₁ g₂ i l hl).aestronglyMeasurable
  have hCmp := VisitGaussianV0704Step83DecoderUniformCursor.measurable_center C B bank X i l hl t g₁ g₂
  have hD : AEStronglyMeasurable D μ := hExec.sub hCmp.aestronglyMeasurable
  have hFixed (P : E) : Integrable (fun w=>‖D (P,w)‖^2) (baseMeasure d) ∧
      (∫ w,‖D (P,w)‖^2 ∂(baseMeasure d))≤(e^3*((1+‖X‖+Real.sqrt (d:ℝ))+‖P‖))^2 := by
    obtain ⟨j,hj,hEq⟩:=VisitGaussianV0704Step73PhysicalLeafOccurrence.fixed_leaf C B (grad C)
      X P t g₁ g₂ i hi l hlen
    obtain ⟨W⟩:=VisitGaussianV0704Step57WeightedReturns.actual C B bank cost (grad C)
      (grad_lip C) X P t g₁ g₂
    obtain ⟨N⟩:=VisitGaussianV0704Step61NativeCreatorRMS.actual C B bank (grad C)
      (grad_lip C) X P t g₁ g₂ W
    have hu := VisitGaussianV0704Step69TerminalDisplacement.actual C B bank (grad C)
      (grad_lip C) hmode₀ X P t g₁ g₂ N j.val
    have HH := (VisitGaussianV0704Step72WeightedSameTape.actual C B bank cost hmode₀ X P t g₁ g₂ j hj).1
    have hD' : (fun w=>D (P,w))=displacement C B (grad C) X P t g₁ g₂ j.val := by
      funext w
      have h := hEq w
      exact (congrArg₂ (fun (a : Config C.p d) (b : State C.p d)=>
        (toLp 2 a.row.center : E)-center b) h.1 h.2).symm
    have hMem : MemLp (fun w=>D (P,w)) 2 (baseMeasure d) := hD'.symm ▸ hu.1
    refine ⟨(memLp_two_iff_integrable_sq_norm hMem.aestronglyMeasurable).mp hMem,?_⟩
    rw [ColdStartV13.VisitGaussianV0704Step78IntegrateDecoderMomentum.sq_eq hMem.aestronglyMeasurable,hD']
    have hM : M X P=(1+‖X‖+Real.sqrt (d:ℝ))+‖P‖ := by unfold M;ring
    rw [←hM]
    exact pow_le_pow_left₀ lpNorm_nonneg HH 2
  have he : 0≤e := (Precision.ε₀_pos (A:=C.A) (by have := C.k16;omega)).le
  have H := VisitGaussianV0704Step78IntegrateDecoderMomentum.actual D hD
    (e:=e^3) (L:=1+‖X‖+Real.sqrt (d:ℝ)) (pow_nonneg he 3) (by positivity) hFixed
  exact H.imp_right fun h=>h.trans_eq (by congr 2;ring)

end
end ColdStartV13.VisitGaussianV0704Step86DecoderCenterRMS
#print axioms ColdStartV13.VisitGaussianV0704Step86DecoderCenterRMS.actual
