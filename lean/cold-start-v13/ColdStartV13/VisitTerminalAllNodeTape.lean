import ColdStartV13.VisitTerminalAllLayers
import ColdStartV13.VisitActualNativeAncestralChart
namespace ColdStartV13.VisitTerminalAllNodeTape
open Set
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitAncestralStack ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitTerminalAllLayers
noncomputable section
set_option maxHeartbeats 1000000
abbrev N (p depth:ℕ) := {w:Ray p depth // w.1.val<depth ∧ w.2.1∈rootIndices p}
abbrev B (p depth d:ℕ) := Bank (Space d×Space d) (N p depth) (Space d×Space d)
def atNode {p depth:ℕ} (i:Clock p) (hi:i∈rootIndices p) (l:List (Clock p)) (hl:l.length<depth) : N p depth :=
  ⟨rayAt i l hl.le,hl,hi⟩
def level {p depth:ℕ} (j:N p depth) := j.val.1.val
def source {p depth d:ℕ} (g₁ g₂:ℝ) (z:Input p (depth+1) d) : B p depth d :=
  ((z.1.1,comparisonZ g₁ g₂ z),fun n=>(actualW n.val z,actualG g₁ g₂ n.val z))
def gather {p depth d:ℕ} (i:Clock p) (hi:i∈rootIndices p) :
    (l:List (Clock p))→l.length≤depth→B p depth d→Tape (Space d) l.length
  | [],_,x => x.1
  | _::l,h,x =>
    let hl : l.length<depth := by simpa only [List.length_cons,Nat.succ_le_iff] using h
    (gather i hi l hl.le x,x.2 (atNode i hi l hl))
theorem gather_C {p depth d:ℕ} (i:Clock p) (hi:i∈rootIndices p) (l:List (Clock p)) (hl:l.length≤depth) :
    ContDiff ℝ 3 (gather (d:=d) i hi l hl) := by
  induction l with
  | nil => exact contDiff_fst
  | cons j l ih =>
    have hl' : l.length<depth := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    exact (ih hl'.le).prodMk ((contDiff_apply ℝ (Space d×Space d) (atNode i hi l hl')).comp contDiff_snd)
theorem gather_source {p depth d:ℕ} (i:Clock p) (hi:i∈rootIndices p) (l:List (Clock p)) (hl:l.length≤depth)
    (g₁ g₂:ℝ) (z:Input p (depth+1) d) :
    gather i hi l hl (source g₁ g₂ z) = rawTrace g₁ g₂ i z l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hl' : l.length<depth := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    change (gather i hi l _ (source g₁ g₂ z),actualW (rayAt i l hl'.le) z,actualG g₁ g₂ (rayAt i l hl'.le) z)=_
    rw [ih hl'.le]; simp only [rawTrace,actualW,actualG,rayPath_rayAt]; rfl
theorem gather_earlier {p depth d:ℕ} (i:Clock p) (hi:i∈rootIndices p) (l:List (Clock p)) (hl:l.length≤depth)
    (k:ℕ) (hk:l.length≤k) (x:B p depth d) :
    gather i hi l hl (earlier level k x) = gather i hi l hl x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hl' : l.length<depth := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    have hk' : l.length<k := by simpa only [List.length_cons,Nat.succ_le_iff] using hk
    change (gather i hi l _ (earlier level k x),if level (atNode i hi l hl')<k then _ else _) = _
    rw [ih hl'.le hk'.le]
    have hh : level (atNode i hi l hl')<k := hk'
    simp only [hh,ite_true]; rfl
end
end ColdStartV13.VisitTerminalAllNodeTape
#print axioms ColdStartV13.VisitTerminalAllNodeTape.gather_source
#print axioms ColdStartV13.VisitTerminalAllNodeTape.gather_earlier
