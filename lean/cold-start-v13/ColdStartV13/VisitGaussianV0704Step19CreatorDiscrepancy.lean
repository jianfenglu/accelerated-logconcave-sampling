import ColdStartV13.VisitGaussianV0704Step13NativeError
import ColdStartV13.VisitGaussianV0704Step18CreatorLedger

open private ColdStartV13.VisitGaussianV0704Step13NativeError.accumulate_sum
  from ColdStartV13.VisitGaussianV0704Step13NativeError
namespace ColdStartV13.VisitGaussianV0704Step19CreatorDiscrepancy
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianCreatorDeltaRMS
open ColdStartV13.VisitGaussianV0704Step13NativeError ColdStartV13.VisitGaussianV0704Step16PairedTree
open ColdStartV13.VisitGaussianV0704Step18CreatorLedger WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

def implReturn (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d) (k : ℕ) (e : Config C.p d)
    (a : Addr C.p) : E := toLp 2 (execRef C g n k e a).value

def compReturn (C : Data d) (B : ClockBank d) (n : Noise C.p d) (k : ℕ) (s : State C.p d)
    (a : Addr C.p) : E :=
  (((VisitGaussianOffTreeCompareVisit.reference s a).map (visit C B n k)).getD ⟨0,none,[]⟩).ret

private theorem list_ofLp {X : Type} (l : List X) (f : X→E) :
    ofLp ((l.map f).sum)=(l.map (fun a=>ofLp (f a))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ofLp_add,ih]

theorem shift_exec (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d)
    (k : ℕ) (e : Config C.p d) :
    execShift C g n k e=raw C.q k e (implReturn C g n k e) (n e.path .shift) := by
  unfold execShift raw
  rw [ColdStartV13.VisitGaussianV0704Step13NativeError.accumulate_sum]
  simp only [List.map_map,Function.comp_def,implReturn,WithLp.ofLp_toLp]

theorem shift_cmp (C : Data d) (B : ClockBank d) (n : Noise C.p d)
    (k : ℕ) (s : State C.p d) :
    ofLp (step C B n k s).S=raw C.q k s.cfg (compReturn C B n k s) (n s.cfg.path .shift) := by
  unfold step raw rawShift compReturn
  simp only [ofLp_add,ofLp_smul,list_ofLp,radiusRatio]

/-- Original Eq. (881) at the actual creating visit. Both shifts share
exactly its same N and both formal table rows share the same G.
The ordering/index is the creator's active reference list. -/
theorem creation (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (u : Σ k b : ℕ,Paired C b k) (j : Cube C.p) :
    let s := u.2.2
    let f := mate C B g n u j
    let R := radiusRatio C s.cmp
    let frac:=tAt C.p R j/VisitShift.endpoint R
    (toLp 2 f.1.center : E)-toLp 2 f.2.center =
      delta s.exec s.cmp.cfg + frac • ∑ i : Fin (activeRefs s.exec.row).length,
        let a:=(activeRefs s.exec.row).get i
        a.2 • (implReturn C g n (u.1 - 1) s.exec a.1-compReturn C B n (u.1 - 1) s.cmp a.1) := by
  intro s f R frac
  have hp : s.exec.path=s.cmp.cfg.path := congrArg Layout.path s.hLayout
  have ht : s.exec.task=s.cmp.cfg.task := congrArg Layout.task s.hLayout
  have hr : s.exec.row.radius=s.cmp.cfg.row.radius := congrArg (Label.r ∘ Layout.row) s.hLayout
  have hd : s.exec.row.speed=s.cmp.cfg.row.speed := congrArg (Label.δ ∘ Layout.row) s.hLayout
  have hG : readGain n s.exec=ofLp (step C B n (u.1 - 1) s.cmp).G := by
    simp only [step,WithLp.ofLp_toLp,readGain,hp,ht]
  have hF := grid (q:=C.q) (L:=C.L) (u.1 - 1) s.exec s.cmp.cfg s.hLayout
    (implReturn C g n (u.1 - 1) s.exec) (compReturn C B n (u.1 - 1) s.cmp) (n s.exec.path .shift)
    (readGain n s.exec) j
  dsimp only at hF
  rw [←shift_exec C g n,hp,←shift_cmp C B n,hr,hd] at hF
  let v := step C B n (u.1 - 1) s.cmp
  have hRead :
      (toLp 2 (gridRows C.q C.L s.cmp.cfg (ofLp v.S) (readGain n s.exec) j).center : E) =
      (toLp 2 (gridRows C.q C.L s.cmp.cfg (ofLp v.S) (ofLp v.G) j).center : E) :=
    congrArg (fun G : Vec d=>(toLp 2 (gridRows C.q C.L s.cmp.cfg (ofLp v.S) G j).center : E)) hG
  change (toLp 2 (gridRows C.q C.L s.exec (execShift C g n (u.1 - 1) s.exec)
      (readGain n s.exec) j).center : E) -
    toLp 2 (gridRows C.q C.L s.cmp.cfg (ofLp v.S) (readGain n s.exec) j).center = _ at hF
  rw [hRead] at hF
  simp only [f,mate,R,frac,radiusRatio]
  exact hF

/-- A later reference to a stored row inherits the literal
creator discrepancy formula; no recomputation at that reference
address is treated as a new creator. -/
theorem recalled (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    {b k : ℕ} (s : Paired C b k) (past : Log C) (h : Ledger C B g n s past) :
    match s.stamp.current with
    | none => delta s.exec s.cmp.cfg=0
    | some a => ∃ u∈past,u.2.2.cmp.cfg.path=a.address ∧ ∃ j,
      delta s.exec s.cmp.cfg=(toLp 2 (mate C B g n u j).1.center : E)-
        toLp 2 (mate C B g n u j).2.center := by
  have H := h.current
  cases he : s.stamp.current with
  | none =>
    rw [he] at H
    change s.exec.row.center=s.cmp.cfg.row.center at H
    simp only [delta,H,sub_self]
  | some a =>
    rw [he] at H
    obtain ⟨u,hu,ha,_,j,he',hc'⟩:=H
    exact ⟨u,hu,ha,j,by simp only [delta,he',hc']⟩

/-- The exact terminal query displacement Y-x, prior to its
weighted-maximum estimate; the formal row difference is corrected
by the *same* fitted force table, not by a posterior at Y. -/
theorem terminal (C : Data d) {b : ℕ} (s : Paired C b 0) :
    (toLp 2 s.exec.row.center : E)-center s.cmp =
      delta s.exec s.cmp.cfg-readCorrection s.cmp := by
  unfold center delta
  abel

end
end ColdStartV13.VisitGaussianV0704Step19CreatorDiscrepancy
#print axioms ColdStartV13.VisitGaussianV0704Step19CreatorDiscrepancy.creation
#print axioms ColdStartV13.VisitGaussianV0704Step19CreatorDiscrepancy.recalled
