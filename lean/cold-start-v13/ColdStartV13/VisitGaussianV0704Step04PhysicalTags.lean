import ColdStartV13.VisitGaussianV0704Step03PhysicalPacket
import ColdStartV13.VisitGaussianPhysicalPrivateBlocks

open private ColdStartV13.VisitGaussianOffTreeAuxProduct.option_preserving
  from ColdStartV13.VisitGaussianOffTreeAuxProduct
namespace ColdStartV13.VisitGaussianV0704Step04PhysicalTags
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeChildCylinder ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianOffTreeAuxRequests ColdStartV13.VisitGaussianPhysicalPrivateBlocks
open ColdStartV13.VisitGaussianV0704Step03PhysicalPacket ColdStartV13.VisitGaussianSupply
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

def Label (C : Data d) (k : ℕ) (cfg : Config C.p d) : Option (Ref cfg)→Type
  | none => Unit
  | some j => KR C k cfg j

instance (C : Data d) (k : ℕ) (cfg : Config C.p d) (j : Option (Ref cfg)) :
    Fintype (Label C k cfg j) := by
  cases j with
  | none => exact inferInstanceAs (Fintype Unit)
  | some j => exact inferInstanceAs (Fintype (KR C k cfg j))

def kinds (C : Data d) (cfg : Config C.p d) : List (Option (Ref cfg)) :=
  none::(List.finRange (activeRefs cfg.row).length).map some

def rows (C : Data d) (k : ℕ) (cfg : Config C.p d) : Option (Ref cfg)→List (Request C.p)
  | none => [(cfg.path,.shift)]
  | some j => refList C k cfg j

def tag (C : Data d) (k : ℕ) (cfg : Config C.p d) :
    (j:Option (Ref cfg))→Label C k cfg j→Request C.p
  | none,_ => (cfg.path,.shift)
  | some j,i => (refList C k cfg j).get i

theorem tags_flat (C : Data d) (k : ℕ) (cfg : Config C.p d) :
    (kinds C cfg).flatMap (rows C k cfg)=forMark C k cfg := by
  have hR : (List.finRange (activeRefs cfg.row).length).map (refList C k cfg)=
      (activeRefs cfg.row).map (fun a=>((referCfg cfg a.1).map (fixedRequests C k)).getD []) := by
    simp only [refList,rowAt,List.finRange,List.map_ofFn,Function.comp_def,List.get_eq_getElem]
    exact List.ofFn_getElem_eq_map (activeRefs cfg.row)
      (fun a=>((referCfg cfg a.1).map (fixedRequests C k)).getD [])
  unfold kinds forMark
  simp only [List.flatMap_cons,List.flatMap_map,rows,List.singleton_append]
  congr 1
  change ((List.finRange (activeRefs cfg.row).length).map (refList C k cfg)).flatten=_
  rw [hR]
  simp only [referenceEntries,List.flatMap,List.map_map,Function.comp_def]

private theorem tag_mem (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (j : Option (Ref cfg)) (i : Label C k cfg j) : tag C k cfg j i∈rows C k cfg j := by
  cases j with
  | none => exact List.mem_singleton_self _
  | some j => exact List.get_mem _ _

private theorem kinds_mem (C : Data d) (cfg : Config C.p d) (j : Option (Ref cfg)) :
    j∈kinds C cfg := by cases j <;> simp [kinds,List.mem_finRange]

/-- Native address injectivity of the actually read packet, exposed
directly from the already fixed physical layout and original
disjoint request trace. No independent child draws are an input. -/
theorem tag_injective (C : Data d) {b k : ℕ} {cfg : Config C.p d}
    (ready : Ready C b (k+1) cfg) (task : cfg.task=.physical) :
    Function.Injective (fun z : Σ j : Option (Ref cfg),Label C k cfg j=>tag C k cfg z.1 z.2) := by
  have hn : (forMark C k cfg).Nodup := by
    have H := requests_nodup C ready (fun _=>0) (fun _ _=>0)
    change (fixedRequests C (k+1) cfg).Nodup at H
    rw [requests_succ C k cfg (by rw [task];decide)] at H
    exact (List.nodup_append'.mp H).1
  rw [←tags_flat] at hn
  obtain ⟨hGroup,hPair⟩:=List.nodup_flatMap.mp hn
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  by_cases he : a=b
  · subst b
    cases a with
    | none => cases i;cases j;rfl
    | some a =>
      have h := (hGroup (some a) (kinds_mem C cfg (some a))).injective_get e
      change i=j at h
      subst j
      rfl
  · obtain ⟨u,hu⟩:=List.mem_iff_get.mp (kinds_mem C cfg a)
    obtain ⟨v,hv⟩:=List.mem_iff_get.mp (kinds_mem C cfg b)
    subst a b
    have hneq : u≠v := fun hh=>he (congrArg (kinds C cfg).get hh)
    change tag C k cfg ((kinds C cfg).get u) i=tag C k cfg ((kinds C cfg).get v) j at e
    have hi := tag_mem C k cfg _ i
    have hj := tag_mem C k cfg _ j
    rcases lt_or_gt_of_ne hneq with hl|hl
    · exact ((List.disjoint_left.mp (hPair.rel_get_of_lt hl)) hi (e.symm ▸ hj)).elim
    · exact ((List.disjoint_left.mp (hPair.rel_get_of_lt hl)) hj (e ▸ hi)).elim

/-- The packet in Step03, on the literal original global Gaussian
realization, pushes exactly to its product law. The one N singleton
is extracted without adding a G singleton. -/
theorem source (C : Data d) {b k : ℕ} {cfg : Config C.p d}
    (ready : Ready C b (k+1) cfg) (task : cfg.task=.physical) (t : ℕ) :
    HasLaw (fun w : Realization d=>readPacket C k cfg ((VisitGaussianSupply.source w).step C.p t).fresh)
      (packetMeasure C k cfg) (baseMeasure d) := by
  let P := fun j : Option (Ref cfg)=>Measure.pi (fun _ : Label C k cfg j=>γ)
  let ref := Measure.pi (fun j : Ref cfg=>Measure.pi (fun _ : KR C k cfg j=>γ))
  let A := ColdStartV13.VisitGaussianOffTreeAuxProduct.option_preserving P
  let h₁ := measurePreserving_funUnique γ Unit
  have flip := ((MeasurePreserving.id ref).prod h₁).comp A
  have hNative := VisitGaussianOffTreeNativeCylinder.physical (d:=d) t (tag C k cfg) (tag_injective C ready task)
  exact flip.hasLaw.comp hNative

end
end ColdStartV13.VisitGaussianV0704Step04PhysicalTags
#print axioms ColdStartV13.VisitGaussianV0704Step04PhysicalTags.tag_injective
#print axioms ColdStartV13.VisitGaussianV0704Step04PhysicalTags.source
