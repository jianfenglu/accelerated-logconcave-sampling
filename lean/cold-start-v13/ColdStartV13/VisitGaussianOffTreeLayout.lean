import ColdStartV13.VisitNoisePathTrace

namespace ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitController ColdStartV13.VisitGrid
noncomputable section

/-- Everything controlling native child labels and availability, with
only the random formal center removed. -/
structure Label (p : ℕ) where
  r : ℝ
  δ : ℝ
  refs : List (Addr p × ℝ)

def label {p d : ℕ} (row : Stored p d) : Label p :=
  ⟨row.radius,row.speed,row.refs⟩

def scopeLabels {p d : ℕ} (scope : Scope p d) : List (Key p → Option (Label p)) :=
  scope.map (fun tbl key=>(tbl key).map label)

structure Layout (p : ℕ) where
  row : Label p
  scope : List (Key p → Option (Label p))
  path : List (Edge p)
  task : Task

def layout {p d : ℕ} (cfg : Config p d) : Layout p :=
  ⟨label cfg.row,scopeLabels cfg.scope,cfg.path,cfg.task⟩

private theorem lookup {p d : ℕ} (scope : Scope p d) (a : Addr p) :
    (scope.getRow a).map label =
      ((scopeLabels scope)[a.1]?).bind (fun tb => tb a.2) := by
  simp only [Scope.getRow,scopeLabels,List.getElem?_map]
  cases scope[a.1]? with
  | none => rfl
  | some tb => rfl

/-- Scope append and child-grid layout do not inspect either W or G. -/
theorem grid {p d : ℕ} (q L : ℝ) {cfg cfg' : Config p d}
    (h : layout cfg = layout cfg') (S G S' G' : Vec d) (i : Cube p) :
    label (gridRows q L cfg S G i) = label (gridRows q L cfg' S' G' i) := by
  have he := congrArg Layout.row h
  have hr := congrArg Label.r he
  have hδ := congrArg Label.δ he
  have hR := congrArg Label.refs he
  have hs := congrArg (List.length ∘ Layout.scope) h
  simp only [Function.comp_apply,layout,scopeLabels,List.length_map] at hs
  simp only [layout,label] at hr hδ hR
  simp [gridRows,label,hr,hδ,hR,hs]

/-- Every native output at a fixed observation label has the same
radius, speed, reference coefficients, path and creator table scope in
both traversals, even when the actual shifts/centers differ. -/
theorem output {p d : ℕ} (q L : ℝ) {cfg cfg' : Config p d}
    (h : layout cfg = layout cfg') (S G S' G' : Vec d) (i : Clock p) :
    layout (outputCfg cfg (gridRows q L cfg S G) i) =
      layout (outputCfg cfg' (gridRows q L cfg' S' G') i) := by
  have ht := congrArg Layout.task h
  have hp := congrArg Layout.path h
  have hs := congrArg Layout.scope h
  have hd := congrArg (Label.δ ∘ Layout.row) h
  have hg := grid q L h S G S' G'
  have ht' : (fun key:Key p=>((Sum.elim (fun _=>none) (fun j=>some (gridRows q L cfg S G j))) key).map label) =
      (fun key:Key p=>((Sum.elim (fun _=>none) (fun j=>some (gridRows q L cfg' S' G' j))) key).map label) := by
    funext key
    cases key with
    | inl _ => rfl
    | inr j => exact congrArg some (hg j)
  simp only [layout,Function.comp_apply,label] at hd
  have hr := congrArg Label.r (hg (outIndex i))
  have hf := congrArg Label.refs (hg (outIndex i))
  simp only [label] at hr hf
  simp only [layout] at ht hp hs
  simp only [layout,outputCfg,label,scopeLabels,List.map_append,List.map_cons,List.map_nil]
  simp only [scopeLabels] at hs
  rw [hr,hf,hd,hs,ht',hp,ht]

/-- Fixed reference request preserves the matched creator-table label.
A missing reference is missing in both runs; no fabricated row. -/
theorem reference {p d : ℕ} {cfg cfg' : Config p d}
    (h : layout cfg = layout cfg') (a : Addr p) :
    (referCfg cfg a).map layout = (referCfg cfg' a).map layout := by
  have hs := congrArg Layout.scope h
  have hp := congrArg Layout.path h
  have hm : (cfg.scope.getRow a).map label = (cfg'.scope.getRow a).map label := by
    rw [lookup,lookup]
    exact congrArg (fun s : List (Key p → Option (Label p)) =>
      (s[a.1]?).bind (fun tb=>tb a.2)) hs
  simp only [referCfg,Option.map_map]
  have e (c : Config p d) :
      (layout ∘ (fun (r : Stored p d)=>{ c with row:=r, path:=.reference a :: c.path, task:=.auxiliary })) =
      (fun l : Label p=> ⟨l,scopeLabels c.scope,.reference a :: c.path,.auxiliary⟩) ∘ label := rfl
  rw [e,e,←Option.map_map,←Option.map_map,hm]
  exact congrArg (fun f : Label p → Layout p => (Option.map f) ((cfg'.scope.getRow a).map label))
    (by funext l; rw [show scopeLabels cfg.scope = scopeLabels cfg'.scope from hs,
      show cfg.path = cfg'.path from hp])

theorem active {p d : ℕ} {cfg cfg' : Config p d}
    (h : layout cfg = layout cfg') : activeRefs cfg.row = activeRefs cfg'.row := by
  unfold activeRefs
  rw [show cfg.row.refs=cfg'.row.refs from congrArg (Label.refs ∘ Layout.row) h]
end
end ColdStartV13.VisitGaussianOffTreeLayout
#print axioms ColdStartV13.VisitGaussianOffTreeLayout.output
#print axioms ColdStartV13.VisitGaussianOffTreeLayout.reference
