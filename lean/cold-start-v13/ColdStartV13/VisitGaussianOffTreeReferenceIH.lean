import ColdStartV13.VisitGaussianOffTreeFiniteReplay
import ColdStartV13.VisitGaussianOffTreeReferenceMass
import ColdStartV13.VisitGaussianOffTreeVarianceBlock

namespace ColdStartV13.VisitGaussianOffTreeReferenceIH
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeStoredForces ColdStartV13.VisitGaussianOffTreeFiniteReplay
open ColdStartV13.VisitGaussianOffTreeReferenceMass ColdStartV13.VisitGaussianOffTreeVarianceBlock
open MeasureTheory ProbabilityTheory
noncomputable section
universe u
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

theorem reference_exists {p : ℕ} (s : State p d)
    (hg : Good s.cfg) (x : Addr p×ℝ) (hx : x∈activeRefs s.cfg.row) :
    ∃ s',VisitGaussianOffTreeCompareVisit.reference s x.1=some s' := by
  have h := hg.1.1 x (List.mem_of_mem_filter hx)
  cases he : s.cfg.scope.getRow x.1 with
  | none => simp [he] at h
  | some row =>
    refine ⟨{s with cfg:={s.cfg with row:=row,path:=.reference x.1::s.cfg.path,task:=.auxiliary}},?_⟩
    simp only [VisitGaussianOffTreeCompareVisit.reference,referCfg,he,Option.map_some]

/-- Reference half of an actual auxiliary induction. The previous
depth theorem is applied to each native reference state with the same
entry history and its own restricted tape. The returned center is the
saved creator-table force, so it agrees with the shift centering.
No statement of independence is taken as an input. -/
theorem actual {H : Type u} [MeasurableSpace H] (C : Data d)
    (B : ClockBank d) (k : ℕ) (ih : Invariant.{u} C B k)
    {b : ℕ} {cfg : Config C.p d} (s : H→State C.p d)
    (S : Family C b (k+1) cfg s) (hCons : ∀ h,Consistent C (s h)) :
    ∀ j : Ref cfg, ∃ cfg' : Config C.p d, ∃ s' : H→State C.p d,
      referCfg cfg (rowAt cfg j).1=some cfg' ∧
      (∀ h,VisitGaussianOffTreeCompareVisit.reference (s h) (rowAt cfg j).1=some (s' h)) ∧
      Family C (b+1) k cfg' s' ∧ cfg'.task=.auxiliary ∧
      (∀ h,(s h).forces (rowAt cfg j).1 =
        C.frame.force (s' h).cfg.row.radius (center (s' h))) ∧
      Measurable (fun p : H×(Slot C k cfg'→E)=>centered C B k cfg' (s' p.1) p.2) ∧
      ∀ h,(Measure.pi (fun _ : Slot C k cfg'=>γ)).map (centered C B k cfg' (s' h)) =
        normal (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) k)/childSpeed cfg j) := by
  classical
  intro j
  let a := rowAt cfg j
  have hj : a∈activeRefs cfg.row := List.get_mem _ _
  let silent : State C.p d := ⟨cfg,fun _=>0⟩
  obtain ⟨s₀,hs₀⟩:=reference_exists silent (VisitGaussianOffTreeLive.shapes C S.ready.1).1 a hj
  have hcfg : referCfg cfg a.1=some s₀.cfg := by
    have H := congrArg (Option.map State.cfg) hs₀
    cases e : referCfg cfg a.1 with
    | none => simp [VisitGaussianOffTreeCompareVisit.reference,silent,e] at H
    | some r => simpa [VisitGaussianOffTreeCompareVisit.reference,silent,e] using H
  have hEx (h:H) : ∃ s' : State C.p d,VisitGaussianOffTreeCompareVisit.reference (s h) a.1=some s' := by
    apply reference_exists (s h) (VisitGaussianOffTreeLive.shapes C (S.live h).1).1
    rw [VisitGaussianOffTreeLayout.active (S.layout h)]
    exact hj
  choose s' hs' using hEx
  have Sf := VisitGaussianOffTreeHistoryState.reference S a.1 hcfg hs'
  have hC' (h:H) := reference_consistent C (hCons h) a.1 (hs' h)
  have hRel (h:H) := reference_entry C (hCons h) a.1 (hs' h)
  have hNom : s₀.cfg.task=.auxiliary ∧ s₀.cfg.row.speed=childSpeed cfg j := by
    unfold referCfg at hcfg
    cases hh : cfg.scope.getRow a.1 with
    | none => simp [hh] at hcfg
    | some row =>
      have he : ({cfg with row:=row,path:=.reference a.1::cfg.path,task:=.auxiliary} : Config C.p d)=s₀.cfg :=
        by simpa only [hh,Option.map_some,Option.some.injEq] using hcfg
      rw [←he]
      refine ⟨rfl,?_⟩
      change row.speed=((cfg.scope.getRow a.1).map Stored.speed).getD 0
      simp only [hh,Option.map_some,Option.getD_some]
  have hi := ih (H:=H) (b:=b+1) (cfg:=s₀.cfg) s' Sf hC' hNom.1
  exact ⟨s₀.cfg,s',hcfg,hs',Sf,hNom.1,hRel,hi.1,fun h=>by simpa only [normal,hNom.2] using hi.2 h⟩
end
end ColdStartV13.VisitGaussianOffTreeReferenceIH
#print axioms ColdStartV13.VisitGaussianOffTreeReferenceIH.actual
