import ColdStartV13.VisitGaussianPhysicalReplayW
import ColdStartV13.VisitGaussianV0704NativeFamily

namespace ColdStartV13.VisitGaussianV0704Step02PhysicalHistory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareRoot
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeStoredForces
open ColdStartV13.VisitGaussianPhysicalReplayW ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitGaussianOffTreeSolve (Valid)
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

set_option maxHeartbeats 390000 in
theorem replay_family {H : Type*} [MeasurableSpace H]
    (C : Data d) (X : E) (Z : H→E) (hZ : Measurable Z)
    (W G : List (Edge C.p)→H→E)
    (hW : ∀ p,Measurable (W p)) (hG : ∀p,Measurable (G p))
    (i : Clock C.p) (l : List (Clock C.p)) (hl : l.length<C.k/2) :
    let states := fun h=>replay C X (Z h) (fun p=>W p h) (fun p=>G p h) i l
    Family C l.length (C.k/2-(l.length+1)) (nominal C i l) states ∧
      ∀ h,Consistent C (states h) := by
  classical
  intro states
  induction l with
  | nil => exact ⟨root C X Z hZ i,fun h=>VisitGaussianOffTreeStoredForces.root C .physical X (Z h) i⟩
  | cons j l ih =>
    let k:=C.k/2-(l.length+2)
    let previous := fun h=>replay C X (Z h) (fun p=>W p h) (fun p=>G p h) i l
    have h₀ : l.length<C.k/2 := by simp only [List.length_cons] at hl;omega
    obtain ⟨hF,hc⟩:=ih h₀
    have hk : C.k/2-(l.length+1)=k+1 := by
      dsimp only [k]
      simp only [List.length_cons] at hl
      omega
    rw [hk] at hF
    have P := output C hF hc (W (nodePath i l)) (G (nodePath i l)) (hW _) (hG _) j
    let hv (h : H) : Valid C (previous h).cfg.row.radius
        (radiusRatio C (previous h)) (previous h).cfg.row.speed :=
      VisitGaussianOffTreeLive.valid C (hF.live h)
    let v (h : H) : Step d :=
      ⟨restore C (previous h) (W (nodePath i l) h),W (nodePath i l) h,G (nodePath i l) h⟩
    let next (h : H) : State C.p d := advance C (previous h) (hv h) (v h) j
    change Family C (l.length+1) k (nominal C i (j::l)) next ∧
      ∀h,Consistent C (next h) at P
    have hEq : next=states := by
      funext h
      change advance C (previous h) (hv h) (v h) j =
        (if hp : Valid C (previous h).cfg.row.radius (radiusRatio C (previous h))
            (previous h).cfg.row.speed then advance C (previous h) hp (v h) j else previous h)
      rw [dite_eq_left (hv h)]
    rw [hEq] at P
    exact P
end
end ColdStartV13.VisitGaussianV0704Step02PhysicalHistory
#print axioms ColdStartV13.VisitGaussianV0704Step02PhysicalHistory.replay_family
