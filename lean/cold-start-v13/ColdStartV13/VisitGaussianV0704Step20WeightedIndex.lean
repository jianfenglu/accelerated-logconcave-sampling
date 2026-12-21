import ColdStartV13.VisitGaussianV0704NativeFamily
import ColdStartV13.VisitGaussianV0704Step17FixedTrace
import ColdStartV13.VisitErrorWeights
import ColdStartV13.VisitScheduledAccuracy

namespace ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianV0704Step16PairedTree ColdStartV13.VisitGaussianV0704Step17FixedTrace
open ColdStartV13.VisitErrorWeights MeasureTheory
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

def forest (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) : List (Entry C) :=
  (rootIndices C.p).flatMap (fun i=>
    trace C B g n (C.k/2-1) 0 (VisitGaussianV0704Step16PairedTree.root C X Z .physical i))

def label {C : Data d} (v : Entry C) : Layout C.p := layout v.2.2.exec

/-- Geometric finite indexing is independent of the elementary tape
and numerical returns, on the exact manuscript DFS call list. -/
theorem forest_layout (C : Data d) (B : ClockBank d) (g g' : Vec d→Vec d) (n n' : Noise C.p d)
    (X Z X' Z' : E) :
    (forest C B g n X Z).map label=(forest C B g' n' X' Z').map label := by
  unfold forest
  rw [List.map_flatMap,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  have F := VisitGaussianV0704Step02PhysicalHistory.root C X
    (fun _ : Unit=>Z) measurable_const i
  have F' := VisitGaussianV0704Step02PhysicalHistory.root C X'
    (fun _ : Unit=>Z') measurable_const i
  have h : layout (VisitGaussianV0704Step16PairedTree.root C X Z .physical i).exec =
      layout (VisitGaussianV0704Step16PairedTree.root C X' Z' .physical i).exec :=
    (F.layout ()).trans (F'.layout ()).symm
  have H := fixed_trace C B g g' n n' (C.k/2-1) 0 h
  have hLabel : (label : Entry C→Layout C.p)=(layout ∘ Prod.snd) ∘ execRead := rfl
  rw [hLabel]
  simpa only [List.map_map] using H

def nominal (C : Data d) (B : ClockBank d) : List (Entry C) :=
  forest C B (fun _=>0) (fun _ _=>0) 0 0

abbrev I (C : Data d) (B : ClockBank d) := Fin (nominal C B).length

theorem forest_length (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d) (X Z : E) :
    (forest C B g n X Z).length=(nominal C B).length := by
  have h := congrArg List.length (forest_layout C B g (fun _=>0) n (fun _ _=>0) X Z 0 0)
  simp only [List.length_map] at h
  change (forest C B g n X Z).length=(forest C B (fun _=>0) (fun _ _=>0) 0 0).length
  exact h

def entryAt (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d) (X Z : E)
    (i : I C B) : Entry C :=
  (forest C B g n X Z).get ⟨i.val,(forest_length C B g n X Z).symm ▸ i.isLt⟩

theorem at_label (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (i : I C B) :
    label (entryAt C B g n X Z i)=label ((nominal C B).get i) := by
  have h := forest_layout C B g (fun _=>0) n (fun _ _=>0) X Z 0 0
  have hi : i.val<((nominal C B).map label).length := by simpa only [List.length_map] using i.isLt
  have hget : ((forest C B g n X Z).map label).get ⟨i.val,(by rw [h];exact hi)⟩ =
      ((nominal C B).map label).get ⟨i.val,hi⟩ := by
    have e : ((forest C B g n X Z).map label)[i.val]? =
        ((nominal C B).map label)[i.val]? := congrArg (fun l=>l[i.val]?) h
    rw [List.getElem?_eq_getElem (by rw [h];exact hi),List.getElem?_eq_getElem hi] at e
    exact Option.some.inj e
  simpa only [entryAt,List.get_eq_getElem,List.getElem_map] using hget

private theorem live_path {a k s b : ℕ} {cfg : Config (s*a) d}
    (H : VisitStorageBridge.Live a k s d b cfg) : cfg.path.length=b+1 := by
  induction H with
  | root task X Z i => rfl
  | @reference b cfg cfg' prev p hp hD ih =>
    unfold referCfg at hp
    cases e:cfg.scope.getRow p with
    | none => simp [e] at hp
    | some r =>
      have he : {cfg with row:=r,path:=.reference p::cfg.path,task:=.auxiliary}=cfg' :=
        Option.some.inj (by simpa only [e,Option.map_some] using hp)
      rw [←he]
      change cfg.path.length+1=(b+1)+1
      rw [ih]
  | output _ S G i _ ih =>
    simp only [outputCfg,List.length_cons,ih,Nat.add_assoc]

/-- Return rank and reference-call depth are the original scheduled
ones. Creator depth is represented separately in the creator ledger. -/
theorem rank_path {C : Data d} (v : Entry C) :
    v.1+ (label v).path.length=C.k/2 := by
  have hh : v.2.1+v.1+1=C.k/2 := v.2.2.hExec.2
  have hpath : v.2.2.exec.path.length=v.2.1+1 := live_path v.2.2.hExec.1
  change v.1+v.2.2.exec.path.length=C.k/2
  rw [hpath]
  omega

def weight {C : Data d} (v : Entry C) : ℝ :=
  outputs C.q v.1 (v.2.2.exec.row.radius*v.2.2.exec.row.speed)

theorem weight_fixed (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (i : I C B) :
    weight (entryAt C B g n X Z i)=weight ((nominal C B).get i) := by
  let e:=entryAt C B g n X Z i
  let c:=(nominal C B).get i
  have h : label e=label c := at_label C B g n X Z i
  have hR : e.1=c.1 := by
    have h₁:=rank_path e
    have h₂:=rank_path c
    rw [h] at h₁
    omega
  have hr : e.2.2.exec.row.radius=c.2.2.exec.row.radius :=
    congrArg (Label.r ∘ Layout.row) h
  have hδ : e.2.2.exec.row.speed=c.2.2.exec.row.speed :=
    congrArg (Label.δ ∘ Layout.row) h
  change outputs C.q e.1 (e.2.2.exec.row.radius*e.2.2.exec.row.speed)=
    outputs C.q c.1 (c.2.2.exec.row.radius*c.2.2.exec.row.speed)
  exact congrArg₂ (outputs C.q) hR (congrArg₂ (·*·) hr hδ)

end
end ColdStartV13.VisitGaussianV0704Step20WeightedIndex
#print axioms ColdStartV13.VisitGaussianV0704Step20WeightedIndex.forest_layout
#print axioms ColdStartV13.VisitGaussianV0704Step20WeightedIndex.weight_fixed
