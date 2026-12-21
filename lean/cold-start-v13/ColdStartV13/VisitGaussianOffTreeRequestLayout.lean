import ColdStartV13.VisitGaussianOffTreeLayout
import ColdStartV13.VisitFiniteGaussianLaw
import ColdStartV13.VisitDeterministicDraws
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.VisitGaussianOffTreeRequestLayout
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitNoisePathTrace
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitDeterministicDraws
noncomputable section

private def key {p d : ℕ} (a : Edge p × Option (Config p d)) : Edge p × Option (Layout p) :=
  (a.1,a.2.map layout)

/-- Reconstruct an erased executable row from its immutable layout. -/
private def restoreRow {p d : ℕ} (row : Label p) : Stored p d :=
  ⟨0,row.r,row.δ,row.refs⟩

private def restore {p d : ℕ} (l : Layout p) : Config p d :=
  ⟨restoreRow l.row,l.scope.map (fun tbl key => (tbl key).map restoreRow),l.path,l.task⟩

private theorem restore_layout {p d : ℕ} (cfg : Config p d) :
    restore (layout cfg) = eraseCfg cfg := by
  simp only [restore, layout, eraseCfg, restoreRow, label, eraseRow, scopeLabels, List.map_map]
  congr 1
  apply List.map_congr_left
  intro tbl _
  funext j
  simp only [Function.comp_apply, eraseBlock, Option.map_map]
  cases tbl j <;> rfl

private theorem layout_erase {p d : ℕ} (cfg : Config p d) :
    layout (eraseCfg cfg) = layout cfg := by
  simp only [layout, eraseCfg, label, eraseRow, scopeLabels, List.map_map]
  congr 1
  apply List.map_congr_left
  intro tbl _
  funext j
  simp only [Function.comp_apply, eraseBlock, Option.map_map]
  cases tbl j <;> rfl

private theorem key_erase {p d : ℕ} (x : Entry p d) : key (eraseEntry x) = key x := by
  rcases x with ⟨e, s⟩
  cases s <;> simp only [key, eraseEntry, Option.map_none, Option.map_some, layout_erase]

/-- All child request labels are the same for any actual formal center
and any values read by the controller. These are the original
reference and output layouts, including the decoder-only branch. -/
theorem entries {p d : ℕ} (q L : ℝ) (gradient gradient' : Vec d→Vec d)
    (noise noise' : Noise p d) (k : ℕ) {cfg cfg' : Config p d}
    (h : layout cfg=layout cfg') :
    (childEntries q L gradient noise k cfg).map key =
      (childEntries q L gradient' noise' k cfg').map key := by
  have hErase := congrArg (restore (d:=d)) h
  simp only [restore_layout] at hErase
  have hA := entries_erase q L gradient gradient' noise noise' k cfg
  have hB := entries_erase q L gradient' gradient' noise' noise' k cfg'
  rw [hErase] at hA
  have hE := congrArg (List.map key) (hA.trans hB.symm)
  simpa only [List.map_map, Function.comp_def, key_erase] using hE

private theorem map_flat_congr {A B C : Type*} (k : A→B) (f g : A→List C)
    {xs ys : List A} (h : xs.map k=ys.map k)
    (hf : ∀ x∈xs,∀ y∈ys,k x=k y→f x=g y) :
    xs.flatMap f=ys.flatMap g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hh := List.cons.inj h
      simp only [List.flatMap_cons]
      rw [hf x (by simp) y (by simp) hh.1,ih hh.2]
      intro x₀ hx₀ y₀ hy₀
      exact hf x₀ (by simp [hx₀]) y₀ (by simp [hy₀])

/-- Factoring actual internal calls by their deterministic layouts
gives one ordered finite list on either execution; in particular, the
next child cylinder has no hidden seed-dependent address selection. -/
theorem internal {p d : ℕ} (q L : ℝ) (gradient gradient' : Vec d→Vec d)
    (noise noise' : Noise p d) (k : ℕ) {cfg cfg' : Config p d}
    (h : layout cfg=layout cfg') :
    (internalConfigs q L gradient noise k cfg).map layout =
      (internalConfigs q L gradient' noise' k cfg').map layout := by
  have hErase := congrArg (restore (d:=d)) h
  simp only [restore_layout] at hErase
  have hE := congrArg (List.map layout)
    (internalConfigs_erased q L gradient gradient' noise noise' k _ _ hErase)
  simpa only [List.map_map, Function.comp_def, layout_erase] using hE

theorem requests_eq {p d : ℕ} (q L : ℝ) (gradient gradient' : Vec d→Vec d)
    (noise noise' : Noise p d) (k : ℕ) {cfg cfg' : Config p d}
    (h : layout cfg=layout cfg') :
    requests (internalConfigs q L gradient noise k cfg) =
      requests (internalConfigs q L gradient' noise' k cfg') := by
  have z (cs : List (Config p d)) :
      requests cs = (cs.map layout).flatMap
        (fun c=>(requestRoles c.task).map (fun a=>(c.path,a))) := by
    simp [requests,List.flatMap_map,layout]
  rw [z,z,internal q L gradient gradient' noise noise' k h]

end
end ColdStartV13.VisitGaussianOffTreeRequestLayout
#print axioms ColdStartV13.VisitGaussianOffTreeRequestLayout.requests_eq

#assert_standard_axioms ColdStartV13.VisitGaussianOffTreeRequestLayout.entries
#assert_standard_axioms ColdStartV13.VisitGaussianOffTreeRequestLayout.internal
#assert_standard_axioms ColdStartV13.VisitGaussianOffTreeRequestLayout.requests_eq
