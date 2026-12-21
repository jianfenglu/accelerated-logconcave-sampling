import ColdStartV13.VisitStorageBridge

namespace ColdStartV13.VisitGaussianNativeCreatorStamp
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitStorageBridge
noncomputable section

/-- Proof-only mark of the visit that built a table. Initial table has
no visit creator. This stamp never affects computation or a noise address. -/
structure Birth (p : ℕ) where
  address : List (Edge p)
  scale : ℝ

structure State (p d : ℕ) where
  cfg : Config p d
  rows : List (Option (Birth p))
  current : Option (Birth p)
  size : rows.length=cfg.scope.length

def root {p d : ℕ} (t : Task) (X Z : Vec d) (i : Clock p) : State p d :=
  ⟨initialCfg t X Z i,[none],none,rfl⟩

def introduce {p d : ℕ} (s : State p d) : Birth p :=
  ⟨s.cfg.path,s.cfg.row.radius*s.cfg.row.speed⟩

/-- A new table and every copied output row have the current native
visit as creator. A copied output row changes speed, not its creator
or its stored force-correction coefficients. -/
def output {p d : ℕ} (q L : ℝ) (s : State p d)
    (S G : Vec d) (i : Clock p) : State p d :=
  ⟨outputCfg s.cfg (gridRows q L s.cfg S G) i,
    s.rows++[some (introduce s)],some (introduce s),
    by simp [outputCfg,s.size]⟩

/-- Choosing a reference row inherits the creator from the stored
table at that native address, not from the requesting visit. -/
def reference {p d : ℕ} (s : State p d) (a : Addr p) : Option (State p d) :=
  (s.cfg.scope.getRow a).map (fun r=>
    ⟨{s.cfg with row:=r,path:=.reference a::s.cfg.path,task:=.auxiliary},
      s.rows,s.rows[a.1]?.getD none,s.size⟩)

theorem root_cfg {p d : ℕ} (t : Task) (X Z : Vec d) (i : Clock p) :
    (root t X Z i).cfg=initialCfg t X Z i := rfl

theorem output_cfg {p d : ℕ} (q L : ℝ) (s : State p d) (S G : Vec d) (i : Clock p) :
    (output q L s S G i).cfg=outputCfg s.cfg (gridRows q L s.cfg S G) i := rfl

theorem reference_cfg {p d : ℕ} (s : State p d) (a : Addr p) :
    (reference s a).map State.cfg=referCfg s.cfg a := by
  unfold reference referCfg
  cases s.cfg.scope.getRow a <;> rfl

theorem ref_inherits {p d : ℕ} {s s' : State p d} {a : Addr p}
    (h : reference s a=some s') :
    s'.rows=s.rows ∧ s'.current=s.rows[a.1]?.getD none := by
  unfold reference at h
  cases hh:s.cfg.scope.getRow a with
  | none => simp [hh] at h
  | some r =>
    have e := Option.some.inj (by simpa only [hh,Option.map_some] using h)
    subst s'
    exact ⟨rfl,rfl⟩

/-- A later read of the newly introduced grid block obtains the
actual creator mark. Its formal layout may then be inherited by a
reference at a totally different position in the recursion. -/
theorem birth_of_new_ref {p d : ℕ} (q L : ℝ) (s s' : State p d)
    (S G : Vec d) (i : Clock p) (j : Cube p)
    (h : reference (output q L s S G i) (s.cfg.scope.length,Sum.inr j)=some s') :
    s'.current=some (introduce s) := by
  rw [(ref_inherits h).2]
  change ((s.rows++[some (introduce s)])[s.cfg.scope.length]?).getD none=_
  rw [←s.size,List.getElem?_append_right (by simp)]
  simp

theorem birth_of_old_ref {p d : ℕ} (q L : ℝ) (s s' : State p d)
    (S G : Vec d) (i : Clock p) (a : Addr p) (ha : a.1<s.cfg.scope.length)
    (h : reference (output q L s S G i) a=some s') :
    s'.current=s.rows[a.1]?.getD none := by
  rw [(ref_inherits h).2]
  change ((s.rows++[some (introduce s)])[a.1]?).getD none=_
  rw [List.getElem?_append_left]
  simpa only [s.size] using ha

end
end ColdStartV13.VisitGaussianNativeCreatorStamp
#print axioms ColdStartV13.VisitGaussianNativeCreatorStamp.reference_cfg
#print axioms ColdStartV13.VisitGaussianNativeCreatorStamp.birth_of_new_ref
#print axioms ColdStartV13.VisitGaussianNativeCreatorStamp.birth_of_old_ref
