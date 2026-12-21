import ColdStartV13.VisitGaussianOffTreeFiniteReplay

namespace ColdStartV13.VisitGaussianOffTreeAuxCache
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeFiniteReplay
open ColdStartV13.VisitGaussianOffTreeSolve
open WithLp Finset
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

private theorem task_ref {p : ℕ} {s s' : State p d} {addr : Addr p}
    (ha : reference s addr=some s') : s'.cfg.task=.auxiliary := by
  unfold reference referCfg at ha
  cases h:s.cfg.scope.getRow addr with
  | none => simp [h] at ha
  | some row =>
    have e : ({s with cfg:={s.cfg with row:=row,path:=.reference addr::s.cfg.path,task:=.auxiliary}} :
        State p d)=s' := by simpa only [h,Option.map_some,Option.some.injEq] using ha
    rw [←e]

/-- The off-tree recursion does not read the global cached gain array.
All of its references and outputs remain auxiliary, even if they
reference a table created by a physical ancestor. -/
theorem aux_only (C : Data d) (B : ClockBank d) (n n' : Noise C.p d)
    (ha : ∀ p,n p .auxiliary=n' p .auxiliary) (hN : ∀p,n p .shift=n' p .shift)
    (k : ℕ) (s : State C.p d) (ht : s.cfg.task=.auxiliary) :
    visit C B n k s=visit C B n' k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have hg : readGain n s.cfg=readGain n' s.cfg := by simp [readGain,ht,ha]
    refine VisitGaussianOffTreeCompareSupport.successor C B n n' k s hg (hN _) ?_ ?_
    · intro aw _
      apply Option.map_congr
      intro s' hs'
      exact ih s' (task_ref hs')
    · intro Q S G i _
      exact ih (output s (gridRows C.q C.L s.cfg S G) Q i) ht

/-- Replaying an original auxiliary subtree using the genuine finite
tape gives the same centered return with or without the physical
cache. This permits conditioning on the already revealed global G. -/
theorem actual (C : Data d) (B : ClockBank d) (n : Noise C.p d) (k : ℕ)
    (cfg : Config C.p d) (s : State C.p d)
    (hs : VisitGaussianOffTreeLayout.layout s.cfg=VisitGaussianOffTreeLayout.layout cfg)
    (ht : s.cfg.task=.auxiliary) :
    centered C B k cfg s (project C k cfg n) =
      (visit C B n k s).ret-C.frame.force s.cfg.row.radius (center s) := by
  dsimp only [centered]
  have He : visit C B (inflate C k cfg (fun _=>0) (project C k cfg n)) k s =
      visit C B (inflate C k cfg (fun p=>n p .physical) (project C k cfg n)) k s := by
    apply aux_only _ _ _ _ _ _ _ _ ht
    · intro p
      simp [inflate]
    · intro p
      simp [inflate]
  rw [He,replay C B n k cfg s hs]
end
end ColdStartV13.VisitGaussianOffTreeAuxCache
#print axioms ColdStartV13.VisitGaussianOffTreeAuxCache.aux_only
#print axioms ColdStartV13.VisitGaussianOffTreeAuxCache.actual
