import ColdStartV13.VisitGaussianV0704Step05PhysicalForest
import ColdStartV13.VisitGaussianPhysicalCacheCylinder

open private ColdStartV13.VisitGaussianV0704Step04PhysicalTags.tag_mem
  ColdStartV13.VisitGaussianV0704Step04PhysicalTags.kinds_mem from ColdStartV13.VisitGaussianV0704Step04PhysicalTags
namespace ColdStartV13.VisitGaussianV0704Step06JointCache
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianOffTreeChildCylinder ColdStartV13.VisitGaussianPhysicalLabels
open ColdStartV13.VisitGaussianV0704Step02PhysicalHistory ColdStartV13.VisitGaussianV0704Step04PhysicalTags
open ColdStartV13.VisitGaussianV0704Step05PhysicalForest ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}

def published (C : Data d) := levels C.p (C.k/2-1)
abbrev I (C : Data d) := Fin (published C).length

def nodeAt (C : Data d) (i : I C) := (published C).get i
def cfgAt (C : Data d) (i : I C) := nominal C (nodeAt C i).1 (nodeAt C i).2
def rankAt (C : Data d) (i : I C) := C.k/2-((nodeAt C i).2.length+2)

abbrev Kind (C : Data d) := Σ i : I C,Option (Ref (cfgAt C i))
abbrev Slot (C : Data d) := Σ j : Kind C,Label C (rankAt C j.1) (cfgAt C j.1) j.2
def request (C : Data d) (j : Slot C) : Request C.p :=
  tag C (rankAt C j.1.1) (cfgAt C j.1.1) j.1.2 j.2

theorem ready (C : Data d) (i : I C) :
    Ready C (nodeAt C i).2.length (rankAt C i+1) (cfgAt C i) := by
  have h : nodeAt C i∈levels C.p (C.k/2-1) := List.get_mem _ _
  have hLen := (levels_mem (nodeAt C i)).mp h
  have hr := nominal_ready C (nodeAt C i).1 (nodeAt C i).2 (hLen.2.trans_le (Nat.sub_le _ _))
  unfold rankAt
  rwa [show C.k/2-((nodeAt C i).2.length+2)+1=C.k/2-((nodeAt C i).2.length+1) by
    have := hLen.2
    omega]

private theorem in_packet (C : Data d) (j : Slot C) :
    request C j∈VisitGaussianPhysicalPrivateBlocks.forMark C (rankAt C j.1.1) (cfgAt C j.1.1) := by
  rw [←tags_flat]
  exact List.mem_flatMap.mpr ⟨j.1.2,
    ColdStartV13.VisitGaussianV0704Step04PhysicalTags.kinds_mem C (cfgAt C j.1.1) j.1.2,
    ColdStartV13.VisitGaussianV0704Step04PhysicalTags.tag_mem C
      (rankAt C j.1.1) (cfgAt C j.1.1) j.1.2 j.2⟩

private theorem packaged (C : Data d) (i : I C) :
    (addr (nodeAt C i),VisitGaussianPhysicalPrivateBlocks.forMark C (rankAt C i) (cfgAt C i))∈
      forest C :=
  published_mem C (nodeAt C i) (List.get_mem _ _)

private theorem disjoint_forest (C : Data d)
    {x y : VisitGaussianPhysicalPrivateBlocks.Packet C.p}
    (hx : x∈forest C) (hy : y∈forest C) (hne : x.1≠y.1) : x.2.Disjoint y.2 := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hx
  obtain ⟨j,hj⟩:=List.mem_iff_get.mp hy
  subst x y
  have hij : i≠j:=fun e=>hne (congrArg (Prod.fst ∘ (forest C).get) e)
  have hP := List.pairwise_map.mp (forest_disjoint C)
  rcases lt_or_gt_of_ne hij with h|h
  · exact hP.rel_get_of_lt h
  · exact List.disjoint_comm.mp (hP.rel_get_of_lt h)

/-- Global physical private requests are distinct across every
published W slot, including all original auxiliary descendants of
each packet. -/
theorem request_injective (C : Data d) : Function.Injective (request C) := by
  rintro ⟨⟨i,j⟩,a⟩ ⟨⟨i',j'⟩,a'⟩ h
  by_cases he : i=i'
  · subst i'
    let L := Σ l : Option (Ref (cfgAt C i)),Label C (rankAt C i) (cfgAt C i) l
    have hc : (⟨j,a⟩ : L)=⟨j',a'⟩ :=
      tag_injective C (ready C i) (nominal_task C (nodeAt C i).1 (nodeAt C i).2) h
    exact congrArg (fun z : L=>(⟨⟨i,z.1⟩,z.2⟩ : Slot C)) hc
  · have hPath : addr (nodeAt C i)≠addr (nodeAt C i') := by
      intro h'
      exact he ((levels_nodup C.p (C.k/2-1)).injective_get (addr_injective h'))
    have hD := disjoint_forest C (packaged C i) (packaged C i') hPath
    exact ((List.disjoint_left.mp hD) (in_packet C ⟨⟨i,j⟩,a⟩)
      (by rw [h]; exact in_packet C ⟨⟨i',j'⟩,a'⟩)).elim

def scalarRequest (C : Data d) (j : Slot C×Fin d) : Request C.p×Fin d :=
  (request C j.1,j.2)

theorem scalar_injective (C : Data d) : Function.Injective (scalarRequest C) := by
  intro a b h
  have h₁ : request C a.1=request C b.1 :=
    congrArg (fun z : Request C.p×Fin d=>z.1) h
  have h₂ : a.2=b.2 := congrArg (fun z : Request C.p×Fin d=>z.2) h
  exact Prod.ext (request_injective C h₁) h₂

/-- The actual *single* Gaussian realization gives the unchanged
conditioned physical cache and all disjoint native private scalar
packets. This discharges their joint-product law before history
is constructed from any emitted W. -/
theorem actual (C : Data d) (t : ℕ) (g₁ g₂ : ℝ) (P : Vec d) :
    let H:=C.k/2
    let J:=lift (d:=d) (actualDirection C.p H g₁ g₂)
    HasLaw (fun w : Realization d=>
      (conditionedPhysicalArray C.p H t g₁ g₂ P w,
        fun j : Slot C×Fin d =>((VisitGaussianSupply.source w).step C.p t).fresh
          (request C j.1).1 (request C j.1).2 j.2))
      (((stdGaussian (ArraySpace (actualCount C.p H) d)).map (replaceProjection J (toLp 2 P))).prod
        (Measure.pi fun _ : Slot C×Fin d=>gaussianReal 0 1)) (baseMeasure d) :=
  VisitGaussianPhysicalCacheCylinder.actual (C.k/2) t g₁ g₂ P
    (scalarRequest C) (scalar_injective C)

end
end ColdStartV13.VisitGaussianV0704Step06JointCache
#print axioms ColdStartV13.VisitGaussianV0704Step06JointCache.request_injective
#print axioms ColdStartV13.VisitGaussianV0704Step06JointCache.actual
