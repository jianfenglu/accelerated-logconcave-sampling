import ColdStartV13.VisitGaussianOffTreeChildCylinder
import ColdStartV13.VisitGaussianOffTreeAuxProduct
import ColdStartV13.VisitGaussianOffTreeRequestLayout
import ColdStartV13.VisitGaussianOffTreeReferenceMass

open private ColdStartV13.VisitGaussianOffTreeChildCylinder.g0
  ColdStartV13.VisitGaussianOffTreeChildCylinder.blank from ColdStartV13.VisitGaussianOffTreeChildCylinder

namespace ColdStartV13.VisitGaussianOffTreeAuxRequests
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeRequestLayout
open ColdStartV13.VisitGaussianOffTreeChildCylinder ColdStartV13.VisitGaussianOffTreeAuxProduct
open ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianSupply MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}

def refList (C : Data d) (k : ℕ) (cfg : Config C.p d) (j : Ref cfg) : List (Request C.p) :=
  ((referCfg cfg (rowAt cfg j).1).map (fixedRequests C k)).getD []

def outList (C : Data d) (k : ℕ) (cfg : Config C.p d) (j : Clock C.p) : List (Request C.p) :=
  fixedRequests C k (outputCfg cfg (gridRows C.q C.L cfg 0 0) j)

abbrev KR (C : Data d) (k : ℕ) (cfg : Config C.p d) (j : Ref cfg) :=
  Fin (refList C k cfg j).length
abbrev KO (C : Data d) (k : ℕ) (cfg : Config C.p d) (j : Clock C.p) :=
  Fin (outList C k cfg j).length

private def rowList (C : Data d) (k : ℕ) (cfg : Config C.p d) : Kind (Ref cfg) (Clock C.p)→List (Request C.p)
  | .inl (.some (.some j)) => refList C k cfg j
  | .inl (.some .none) => [(cfg.path,.shift)]
  | .inl .none => [(cfg.path,.auxiliary)]
  | .inr j => outList C k cfg j

private def kinds (C : Data d) (cfg : Config C.p d) : List (Kind (Ref cfg) (Clock C.p)) :=
  [.inl none,.inl (some none)] ++
  ((List.finRange (activeRefs cfg.row).length).map (fun j=>.inl (some (some j)))) ++
  ((List.finRange ((2^C.p)^2+1)).map Sum.inr)

def tag (C : Data d) (k : ℕ) (cfg : Config C.p d) :
    (j : Kind (Ref cfg) (Clock C.p))→Label (KR C k cfg) (KO C k cfg) j→Request C.p
  | .inl (.some (.some j)),a => (refList C k cfg j).get a
  | .inl (.some .none),_ => (cfg.path,.shift)
  | .inl .none,_ => (cfg.path,.auxiliary)
  | .inr j,a => (outList C k cfg j).get a

private theorem tag_mem (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (j : Kind (Ref cfg) (Clock C.p)) (a : Label (KR C k cfg) (KO C k cfg) j) :
    tag C k cfg j a ∈ rowList C k cfg j := by
  cases j with
  | inr j => exact List.get_mem _ _
  | inl q =>
    cases q with
    | none => simp [tag,rowList]
    | some q =>
      cases q with
      | none => simp [tag,rowList]
      | some j => exact List.get_mem _ _

private theorem tag_same (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (j : Kind (Ref cfg) (Clock C.p)) (h : (rowList C k cfg j).Nodup) :
    Function.Injective (tag C k cfg j) := by
  cases j with
  | inr j => exact h.injective_get
  | inl q =>
    cases q with
    | none => intro a b _; cases a; cases b; rfl
    | some q =>
      cases q with
      | none => intro a b _; cases a; cases b; rfl
      | some j => exact h.injective_get

private theorem kinds_all (C : Data d) (cfg : Config C.p d) (j : Kind (Ref cfg) (Clock C.p)) :
    j∈kinds C cfg := by
  cases j with
  | inr j => simp [kinds,List.mem_finRange]
  | inl q =>
    cases q with
    | none => simp [kinds]
    | some q =>
      cases q with
      | none => simp [kinds]
      | some j => simp [kinds,List.mem_finRange]

/-- Read the exact native auxiliary branch cylinders as reference
blocks, elementary N and G, and output blocks. The nominal output
state may use zero shift coordinates since request layout does not
depend on them. -/
theorem native_flatMap (C : Data d) (k : ℕ) (cfg : Config C.p d) (h : cfg.task=.auxiliary) :
    (kinds C cfg).flatMap (rowList C k cfg) = fixedRequests C (k+1) cfg := by
  let RF := List.finRange (activeRefs cfg.row).length
  let OU := List.finRange ((2^C.p)^2+1)
  let own : List (Request C.p) := [(cfg.path,.auxiliary),(cfg.path,.shift)]
  have hRF : RF.map (refList C k cfg) =
      (activeRefs cfg.row).map (fun a=>((referCfg cfg a.1).map (fixedRequests C k)).getD []) := by
    simp only [RF,refList,rowAt,List.finRange,List.map_ofFn,Function.comp_def,List.get_eq_getElem]
    exact List.ofFn_getElem_eq_map (activeRefs cfg.row)
      (fun a=>((referCfg cfg a.1).map (fixedRequests C k)).getD [])
  have hOU :
      OU.map (outList C k cfg) = OU.map (fun i=>
        fixedRequests C k (outputCfg cfg (generatedTable C.q C.L ColdStartV13.VisitGaussianOffTreeChildCylinder.g0 ColdStartV13.VisitGaussianOffTreeChildCylinder.blank k cfg) i)) := by
    apply List.map_congr_left
    intro i _
    have he : ∃ S G,generatedTable C.q C.L ColdStartV13.VisitGaussianOffTreeChildCylinder.g0 ColdStartV13.VisitGaussianOffTreeChildCylinder.blank k cfg=gridRows C.q C.L cfg S G := by
      unfold generatedTable
      exact ⟨_,_,rfl⟩
    obtain ⟨S,G,e⟩:=he
    have hl := VisitGaussianOffTreeLayout.output C.q C.L (cfg:=cfg) rfl (0:Vec d) 0 S G i
    unfold fixedRequests outList
    rw [e]
    exact requests_eq C.q C.L _ _ _ _ k hl
  have hb : blocks C k cfg = [own] ++ RF.map (refList C k cfg) ++ OU.map (outList C k cfg) := by
    rw [hRF,hOU]
    simp [blocks,childEntries,referenceEntries,outputClocks,requestRoles,h,own,OU,List.map_map,Function.comp_def]
  rw [←VisitGaussianOffTreeChildCylinder.flatten,hb]
  simp only [kinds,rowList,RF,OU,List.flatMap_append,List.flatMap_map,
    List.flatMap_cons,List.flatMap_nil,List.flatten_append,List.flatten_cons,List.flatten_nil,
    List.append_nil,own]
  rfl

theorem mem_fixed (C : Data d) (k : ℕ) (cfg : Config C.p d) (h : cfg.task=.auxiliary)
    (j : Kind (Ref cfg) (Clock C.p)) (a : Label (KR C k cfg) (KO C k cfg) j) :
    tag C k cfg j a ∈ fixedRequests C (k+1) cfg := by
  rw [←native_flatMap C k cfg h]
  exact List.mem_flatMap.mpr ⟨j,kinds_all C cfg j,tag_mem C k cfg j a⟩

/-- Address injectivity follows from the literal native list being
Nodup, not an assumed sibling independence property. -/
theorem injective (C : Data d) {b k : ℕ} {cfg : Config C.p d}
    (hr : Ready C b (k+1) cfg) (ha : cfg.task=.auxiliary) :
    Function.Injective (fun z : Σ j : Kind (Ref cfg) (Clock C.p), Label (KR C k cfg) (KO C k cfg) j =>
      tag C k cfg z.1 z.2) := by
  have hN : ((kinds C cfg).flatMap (rowList C k cfg)).Nodup := by
    rw [native_flatMap C k cfg ha]
    exact requests_nodup C hr (fun _=>0) (fun _ _=>0)
  obtain ⟨hGroup,hPair⟩:=List.nodup_flatMap.mp hN
  rintro ⟨a,i⟩ ⟨a',j⟩ e
  by_cases hSame : a=a'
  · subst a'
    change tag C k cfg a i=tag C k cfg a j at e
    have he : i=j := tag_same C k cfg a (hGroup a (kinds_all C cfg a)) e
    cases he
    rfl
  · obtain ⟨u,hu⟩:=List.mem_iff_get.mp (kinds_all C cfg a)
    obtain ⟨v,hv⟩:=List.mem_iff_get.mp (kinds_all C cfg a')
    subst a a'
    have hneq : u≠v := fun hh=>hSame (congrArg (kinds C cfg).get hh)
    change tag C k cfg ((kinds C cfg).get u) i=tag C k cfg ((kinds C cfg).get v) j at e
    have hi := tag_mem C k cfg _ i
    have hj := tag_mem C k cfg _ j
    rcases lt_or_gt_of_ne hneq with hl|hl
    · exact ((List.disjoint_left.mp (hPair.rel_get_of_lt hl)) hi (e ▸ hj)).elim
    · exact ((List.disjoint_left.mp (hPair.rel_get_of_lt hl)) hj (e.symm ▸ hi)).elim

end
end ColdStartV13.VisitGaussianOffTreeAuxRequests
#print axioms ColdStartV13.VisitGaussianOffTreeAuxRequests.injective
