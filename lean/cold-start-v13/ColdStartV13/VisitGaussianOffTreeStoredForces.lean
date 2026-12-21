import ColdStartV13.VisitGaussianOffTreeCompareCenter
import ColdStartV13.VisitGaussianOffTreeCompareRoot

namespace ColdStartV13.VisitGaussianOffTreeStoredForces
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid
open ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareCenter
open ColdStartV13.VisitGaussianOffTreeCompareRoot ColdStartV13.VisitGaussianOffTreeSolve
open WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- Each native address retains the force at the actual solved center
of its creator table. Merely storing an arbitrary measurable force
would center later reference returns incorrectly. -/
def Consistent (C : Data d) (s : State C.p d) : Prop :=
  ∀ a row,s.cfg.scope.getRow a=some row →
    s.forces a=C.frame.force row.radius (center (withRow s row))

/-- The entering center of an actual reference is exactly the center
whose force was saved at that address, not the caller's center. -/
theorem reference_entry (C : Data d) {s s' : State C.p d}
    (h : Consistent C s) (a : Addr C.p) (ha : reference s a=some s') :
    s.forces a=C.frame.force s'.cfg.row.radius (center s') := by
  unfold reference referCfg at ha
  cases hr:s.cfg.scope.getRow a with
  | none => simp [hr] at ha
  | some row =>
    have he : ({s with cfg:={s.cfg with row:=row,path:=.reference a::s.cfg.path,task:=.auxiliary}} : State C.p d)=s' := by
      simpa only [hr,Option.map_some,Option.some.injEq] using ha
    rw [←he]
    exact h a row hr

theorem reference_consistent (C : Data d) {s s' : State C.p d}
    (h : Consistent C s) (a : Addr C.p) (ha : reference s a=some s') :
    Consistent C s' := by
  unfold reference referCfg at ha
  cases hr:s.cfg.scope.getRow a with
  | none => simp [hr] at ha
  | some row =>
    have he : ({s with cfg:={s.cfg with row:=row,path:=.reference a::s.cfg.path,task:=.auxiliary}} : State C.p d)=s' := by
      simpa only [hr,Option.map_some,Option.some.injEq] using ha
    rw [←he]
    exact h

theorem root (C : Data d) (t : Task) (X Z : E) (i : Clock C.p) :
    Consistent C (initial C t X Z i) := by
  rintro ⟨n,key⟩ row hh
  have hi := Scope.getRow_inside (show (((initial C t X Z i).cfg.scope.getRow (n,key)).isSome) by simp [hh])
  have hn : n=0 := by
    change n<1 at hi
    omega
  subst n
  cases key with
  | inl j =>
    have he : row=initialStored (fun b=>X b) (fun b=>Z b) j := by
      exact (Option.some.inj hh).symm
    subst row
    have hc : center (withRow (initial C t X Z i) (initialStored (fun b=>X b) (fun b=>Z b) j)) =
        center (initial C t X Z j) := rfl
    rw [hc,VisitGaussianOffTreeCompareRoot.center_eq]
    rfl
  | inr j =>
    change none=some row at hh
    cases hh

set_option maxHeartbeats 300000 in
/-- Appending the actual numerical solved table preserves every old
force at its creator address, and establishes the force identity for
all new grid rows. The auxiliary covariance step may therefore use
any native reference address without a centering hypothesis. -/
theorem output (C : Data d) (s : State C.p d)
    (hg : Good s.cfg) (hcon : Consistent C s)
    (hv : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed)
    (S G : E) (i : Clock C.p) :
    let Q := forceFit C hv (center s) (normalizedW C s S,G)
    let T := gridRows C.q C.L s.cfg (fun j=>S j) (fun j=>G j)
    Consistent C (VisitGaussianOffTreeCompareVisit.output s T Q i) := by
  intro Q T
  let so := VisitGaussianOffTreeCompareVisit.output s T Q i
  let tb : Key C.p→Option (Stored C.p d) := Sum.elim (fun _=>none) (fun j=>some (T j))
  rintro ⟨n,key⟩ row ha
  change (s.cfg.scope ++ [tb] : Scope C.p d).getRow (n,key)=some row at ha
  by_cases hn:n<s.cfg.scope.length
  · have hrow : s.cfg.scope.getRow (n,key)=some row := by
      simpa only [Scope.getRow_append_of_inside s.cfg.scope tb (n,key) hn] using ha
    have hForce : so.forces (n,key)=s.forces (n,key) := by
      simp only [so,VisitGaussianOffTreeCompareVisit.output,appendForces,ite_eq_right hn.ne]
    have hCenter : center (withRow so row)=center (withRow s row) := by
      unfold center readCorrection
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro a hm
      have hi := Scope.getRow_inside ((hg.2 _ _ hrow).1 a hm)
      change a.2 • appendForces s Q a.1=a.2 • s.forces a.1
      simp only [appendForces,ite_eq_right hi.ne]
    change so.forces (n,key)=_
    rw [hForce,hCenter]
    exact hcon (n,key) row hrow
  · have hhi := Scope.getRow_inside (show (((s.cfg.scope++[tb] : Scope C.p d).getRow (n,key)).isSome) by simp [ha])
    have he : n=s.cfg.scope.length := by
      simp only [List.length_append,List.length_singleton] at hhi
      omega
    subst n
    rw [Scope.getRow_append_index] at ha
    cases key with
    | inl j => cases ha
    | inr j =>
      have hr : row=T j := (Option.some.inj ha).symm
      subst row
      have hC := grid_eq C s hg hv S G i j
      change appendForces s Q (s.cfg.scope.length,Sum.inr j) =
        C.frame.force (T j).radius (center (withRow so (T j)))
      rw [show center (withRow so (T j)) =
        fit C hv (center s) (normalizedW C s S,G) j from hC]
      simp only [appendForces,ite_true,Sum.elim_inr]
      rfl
end
end ColdStartV13.VisitGaussianOffTreeStoredForces
#print axioms ColdStartV13.VisitGaussianOffTreeStoredForces.reference_entry
#print axioms ColdStartV13.VisitGaussianOffTreeStoredForces.root
#print axioms ColdStartV13.VisitGaussianOffTreeStoredForces.output
