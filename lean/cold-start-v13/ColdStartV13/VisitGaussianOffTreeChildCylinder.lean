import ColdStartV13.VisitGaussianOffTreeLive
import ColdStartV13.VisitGaussianOffTreeNativeCylinder

namespace ColdStartV13.VisitGaussianOffTreeChildCylinder
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitGaussianOffTreeNativeCylinder
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
abbrev Request (p : ℕ) := List (Edge p) × NoiseRole

private def blank {p : ℕ} : Noise p d := fun _ _=>0
private def g0 : Vec d→Vec d := fun _=>0

def fixedRequests (C : Data d) (k : ℕ) (cfg : Config C.p d) :=
  requests (internalConfigs C.q C.L g0 blank k cfg)

/-- Head block is the current call's actual primitive requests. Every
subsequent block is one native reference or output subtree, in native
childEntries order. No new request is inserted at a leaf. -/
def blocks (C : Data d) (k : ℕ) (cfg : Config C.p d) : List (List (Request C.p)) :=
  ((requestRoles cfg.task).map (fun role=>(cfg.path,role))) ::
  ((childEntries C.q C.L g0 blank k cfg).map
    (fun u=> (u.2.map (fixedRequests C k)).getD []))

theorem flatten (C : Data d) (k : ℕ) (cfg : Config C.p d) :
    (blocks C k cfg).flatten = fixedRequests C (k+1) cfg := by
  unfold blocks fixedRequests
  rw [internalConfigs]
  simp only [List.flatten_cons,requests,List.flatMap_cons,List.flatMap_assoc]
  congr 1
  change (childEntries C.q C.L g0 blank k cfg).flatMap _ = _
  apply List.flatMap_congr
  rintro ⟨e,ys⟩ _
  cases ys <;> rfl

abbrev Group (C : Data d) (k : ℕ) (cfg : Config C.p d) :=
  Fin (blocks C k cfg).length
abbrev Atom {C : Data d} {k : ℕ} {cfg : Config C.p d} (j : Group C k cfg) :=
  Fin ((blocks C k cfg).get j).length

def request {C : Data d} {k : ℕ} {cfg : Config C.p d}
    (j : Group C k cfg) (i : Atom j) : Request C.p :=
  ((blocks C k cfg).get j).get i

/-- The native partition covers every current request and has no
duplicate across siblings, even with identical numeric center values. -/
theorem partition (C : Data d) {b k : ℕ} {cfg : Config C.p d}
    (h : Ready C b (k+1) cfg) :
    Function.Injective (fun z : Σ j : Group C k cfg, Atom j => request z.1 z.2) ∧
    ∀ a, a∈fixedRequests C (k+1) cfg ↔
      ∃ j : Group C k cfg, ∃ i : Atom j, request j i=a := by
  let bs := blocks C k cfg
  have hT : bs.flatten.Nodup := by
    rw [show bs.flatten=fixedRequests C (k+1) cfg from flatten C k cfg]
    exact requests_nodup C h g0 blank
  obtain ⟨hN,hPair⟩ := List.nodup_flatten.mp hT
  refine ⟨?_,?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ e
    change request i j=request i' j' at e
    have hm : request i j ∈ bs.get i := List.get_mem _ _
    have hm' : request i' j' ∈ bs.get i' := List.get_mem _ _
    rcases lt_trichotomy i i' with hi|hi|hi
    · exact ((List.disjoint_left.mp (hPair.rel_get_of_lt hi)) hm (e ▸ hm')).elim
    · subst i'
      have he : j=j' := (hN _ (List.get_mem _ _)).injective_get e
      cases he
      rfl
    · exact ((List.disjoint_left.mp (hPair.rel_get_of_lt hi)) hm' (e.symm ▸ hm)).elim
  · intro a
    rw [←flatten C k cfg]
    constructor
    · intro ha
      obtain ⟨l,hl,ha⟩:=List.mem_flatten.mp ha
      obtain ⟨j,hj⟩:=List.mem_iff_get.mp hl
      subst l
      obtain ⟨i,hi⟩:=List.mem_iff_get.mp ha
      exact ⟨j,i,hi⟩
    · rintro ⟨j,i,rfl⟩
      exact List.mem_flatten.mpr ⟨bs.get j,List.get_mem _ _,List.get_mem _ _⟩

/-- Actual same-array law of all current and descendant private
cylinders at a fixed physical step. The current auxiliary shift/gain
block and every sibling block are simultaneous marginals of the
original realization, rather than regenerated independent copies. -/
theorem physical (C : Data d) (t : ℕ) {b k : ℕ} {cfg : Config C.p d}
    (h : Ready C b (k+1) cfg) :
    HasLaw (fun (ω : Realization d) (j : Group C k cfg) (i : Atom j) =>
      toLp 2 ((source ω).step C.p t |>.fresh (request j i).1 (request j i).2))
      (Measure.pi (fun j : Group C k cfg=>Measure.pi (fun _ : Atom j=>
        stdGaussian (EuclideanSpace ℝ (Fin d))))) (baseMeasure d) :=
  VisitGaussianOffTreeNativeCylinder.physical t request (partition C h).1

end
end ColdStartV13.VisitGaussianOffTreeChildCylinder
#print axioms ColdStartV13.VisitGaussianOffTreeChildCylinder.physical
