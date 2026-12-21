import ColdStartV13.V0704PairReader
import ColdStartV13.V0704NativeDecoderMarks
import ColdStartV13.VisitGaussianV0704Step12ComparisonLaw
import ColdStartV13.VisitNativeTraceSlots

/-! Push the genuinely measured native comparison center onto the original
canonical two-array read. Only the consumed ancestors need to agree, and the
unused slots in the second array are integrated away. -/
namespace ColdStartV13.V0704CanonicalCenters
open ClockScheduledHstarPrice VisitGrid VisitController VisitArrayConditioning
open VisitGaussianSupply VisitGaussianOffTreeCompareVisit VisitGaussianPhysicalBranch
open VisitGaussianOffTreeHistoryState (GenuineBank)
open VisitGaussianV0704Step06JointCache (I nodeAt)
open VisitGaussianV0704Step09Chronology (A rootDraw count)
open VisitGaussianV0704Step14CoupledImpulse (CArray CNoise CRoot)
open VisitGaussianV0704Step08CacheRead (gain)
open VisitGaussianV0704Step11CanonicalMarks (restrict)
open VisitGaussianV0704Step12ComparisonLaw (read read_actual read_canonical)
open ComparisonPhysicalDraws ComparisonTableTree
open ComparisonTableTree.Frame (nodePath)
open VisitGaussianPhysicalLabels (addr)
open VisitProjectionWeights VisitProjectionCache WithLp
open V0704NativeDecoderMarks (marked)
open MeasureTheory ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "Ω" => E×Realization d
local notation "μ" => Measure.prod (stdGaussian E) (baseMeasure d)

def centerRead (C : Data d) (X : E) (i : Clock C.p) (l : List (Clock C.p))
    (z : A C×(I C→E)) : E :=
  C.frame.physicalCenter X (rootDraw C z.1) (read C z.2)
    (fun v=>readBlock (pickSlot (C.k/2) v) z.1) i l

private theorem centerRead_m (C : Data d) (X : E) (i : Clock C.p) (l : List (Clock C.p)) :
    Measurable (centerRead C X i l) := by
  classical
  have hW (p : List (Edge C.p)) : ∃ k : NNReal,LipschitzWith k
      (fun q : A C×(I C→E)=>read C q.2 p) := by
    let j := (pickSlot (C.k/2) p).val-1
    by_cases hj : j<count C
    · let a : I C := ⟨j,hj⟩
      have e : (fun q : A C×(I C→E)=>read C q.2 p)=(fun q=>q.2 a) := by
        funext q
        change (if h : j<count C then q.2 ⟨j,h⟩ else 0)=q.2 a
        rw [dite_eq_left hj]
      rw [e]
      exact ⟨_,(Frame.pi_eval_lipschitz a).comp LipschitzWith.prod_snd⟩
    · have e : (fun q : A C×(I C→E)=>read C q.2 p)=(fun _=>0) := by
        funext q
        change (if h : j<count C then q.2 ⟨j,h⟩ else 0)=0
        rw [dite_eq_right hj]
      rw [e]
      exact ⟨_,LipschitzWith.const _⟩
  obtain ⟨_,h⟩ := C.frame.physicalCenter_lipschitz (LipschitzWith.const (α:=A C×(I C→E)) X)
    ((readBlock (rootSlot C.p (C.k/2))).lipschitzWith.comp LipschitzWith.prod_fst) hW
    (fun p=>⟨_,(readBlock (pickSlot (C.k/2) p)).lipschitzWith.comp LipschitzWith.prod_fst⟩) i l
  exact h.continuous.measurable

private theorem present (C : Data d) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length<C.k/2-1) :
    ∃ w,(nodePath i l,w)∈physicalWeights C.p (C.k/2) := by
  have H : C.k/2-1+1=C.k/2 := by have := C.k16;omega
  simpa only [H] using VisitNativeTraceSlots.physical_path_present i hi l hl

/-- Removing all unqueried coordinates leaves exactly the same path read. -/
private theorem restrict_eq (C : Data d) (X : E) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length≤C.k/2-1) (z : A C×A C) :
    centerRead C X i l (z.1,restrict C z.2)=pairRead C X i l z := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hlt : l.length<C.k/2-1 := by simp only [List.length_cons] at hl;omega
    have hW := read_canonical C z.2 (nodePath i l) (present C i hi l hlt)
    have hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
    change C.frame.localSolve _ hr.1 hr.2 (centerRead C X i l _) _ _ _=
      C.frame.localSolve _ hr.1 hr.2 (pairRead C X i l z) _ _ _
    rw [ih hlt.le,hW]

private theorem actual_eq (C : Data d) (B : ClockBank d) (X : E) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length≤C.k/2-1) (t : ℕ) (g₁ g₂ : ℝ) (w : Ω) :
    centerRead C X i l (marked C B X t g₁ g₂ w)=
      center (stateAt C B (CNoise C w.1 t g₁ g₂ w.2) X (CRoot C w.1 t g₁ g₂ w.2) i l) := by
  let a := CArray C w.1 t g₁ g₂ w.2
  let z := CRoot C w.1 t g₁ g₂ w.2
  let n := CNoise C w.1 t g₁ g₂ w.2
  have lawReads (l' : List (Clock C.p)) (hm : l'.length≤C.k/2-1) :
      centerRead C X i l' (marked C B X t g₁ g₂ w)=
        C.frame.physicalCenter X z (Wmap C B n X z) (Gmap C n) i l' := by
    induction l' with
    | nil => rfl
    | cons j v ih =>
      have hlt : v.length<C.k/2-1 := by simp only [List.length_cons] at hm;omega
      have hp := present C i hi v hlt
      have hW : read C (marked C B X t g₁ g₂ w).2 (nodePath i v)=
          Wmap C B n X z (nodePath i v) :=
        read_actual C (Wmap C B n X z) (nodePath i v) hp
      have hG : Gmap C n (nodePath i v)=readBlock (pickSlot (C.k/2) (nodePath i v)) a := by
        rw [show Gmap C n (nodePath i v)=VisitGaussianV0704Step08CacheRead.cachedGain (nodePath i v) a from rfl]
        simp only [VisitGaussianV0704Step08CacheRead.cachedGain,gain a _ hp,Option.getD_some,WithLp.toLp_ofLp]
      have hr := radius_bounds C.frame.q_pos C.frame.q_ceil i v
      change C.frame.localSolve _ hr.1 hr.2 (centerRead C X i v _) _ _ _=_
      simp only [Frame.physicalCenter]
      rw [ih hlt.le,hG]
      rw [show (marked C B X t g₁ g₂ w).1=a from rfl,hW]
  have hlt : l.length<C.k/2 := by have := C.k16;omega
  exact (lawReads l hl).trans (matched C B id n X z i l hlt).2.2.1.center.symm

/-- Every actual interior-root comparison path, on the original unconditioned
tape, has the same marginal as its Gaussian pair read; no law assumptions. -/
theorem actual_pair (C : Data d) (B : ClockBank d) (hB : GenuineBank C B) (X : E)
    (i : Clock C.p) (hi : i∈rootIndices C.p) (l : List (Clock C.p))
    (hl : l.length≤C.k/2-1) (t : ℕ) (g₁ g₂ : ℝ) :
    (μ).map (fun w=>center (stateAt C B (CNoise C w.1 t g₁ g₂ w.2)
      X (CRoot C w.1 t g₁ g₂ w.2) i l)) =
      (ScheduledComparisonLaw.baseLaw C.p (C.k/2) d).map (pairRead C X i l) := by
  let F := centerRead C X i l
  let M := marked C B X t g₁ g₂
  let S := Prod.map (id : A C→A C) (restrict C)
  have hF := centerRead_m C X i l
  have hM := V0704NativeDecoderMarks.joint_law C B hB X t g₁ g₂
  have hS : MeasurePreserving S (ScheduledComparisonLaw.baseLaw C.p (C.k/2) d)
      ((stdGaussian (A C)).prod (Measure.pi (fun _ : I C=>stdGaussian E))) :=
    (MeasurePreserving.id (stdGaussian (A C))).prod (VisitGaussianV0704Step11CanonicalMarks.law C)
  have h₁ : (fun w : Ω=>center (stateAt C B (CNoise C w.1 t g₁ g₂ w.2)
      X (CRoot C w.1 t g₁ g₂ w.2) i l))=F ∘ M := funext fun w=>(actual_eq C B X i hi l hl t g₁ g₂ w).symm
  have h₂ : pairRead C X i l=F ∘ S := funext fun z=>(restrict_eq C X i hi l hl z).symm
  rw [h₁,h₂,←Measure.map_map hF (V0704NativeDecoderMarks.measurable_marked C B hB X t g₁ g₂),
    ←Measure.map_map hF hS.measurable,hM.map_eq,hS.map_eq]

end
end ColdStartV13.V0704CanonicalCenters
#print axioms ColdStartV13.V0704CanonicalCenters.actual_pair
