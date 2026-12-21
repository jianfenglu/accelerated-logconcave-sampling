import ColdStartV13.VisitGaussianV0704ConditionedTape
import ColdStartV13.VisitGaussianV0704Step07PacketProduct
import ColdStartV13.VisitGaussianV0704Step08CacheRead
import ColdStartV13.VisitGaussianPhysicalPrefixReplay

open private ColdStartV13.VisitGaussianOffTreeTapePull.noncached
  from ColdStartV13.VisitGaussianOffTreeTapePull
namespace ColdStartV13.VisitGaussianV0704Step09Chronology
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianOffTreeAuxRequests ColdStartV13.VisitGaussianOffTreeChildCylinder
open ColdStartV13.VisitGaussianOffTreeReferenceMass (rowAt)
open ColdStartV13.VisitGaussianPhysicalPrefixReplay ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianPhysicalReplayW (replay)
open ColdStartV13.VisitGaussianV0704Step02PhysicalHistory ColdStartV13.VisitGaussianV0704Step03PhysicalPacket
open ColdStartV13.VisitGaussianV0704Step06JointCache ColdStartV13.VisitGaussianV0704Step08CacheRead
open ColdStartV13.VisitGaussianPhysicalLabels ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
open ColdStartV13.VisitProjectionCache ColdStartV13.VisitArrayConditioning ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonPhysicalDraws MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

abbrev count (C : Data d) := (published C).length

/-- The unused extension of the type family beyond its finite horizon
is never evaluated by replay. Its modulo value keeps uniform types,
while each evaluated index is exactly the original Fin position. -/
def slotAt (C : Data d) (hN : 0<count C) (j : ℕ) : I C := ⟨j%count C,Nat.mod_lt _ hN⟩
abbrev T (C : Data d) (hN : 0<count C) (j : ℕ) :=
  Packet C (rankAt C (slotAt C hN j)) (cfgAt C (slotAt C hN j))
def P (C : Data d) (hN : 0<count C) (j : ℕ) : Measure (T C hN j) :=
  packetMeasure C (rankAt C (slotAt C hN j)) (cfgAt C (slotAt C hN j))

private theorem decorate_gain (C : Data d) (a : A C) (n : Noise C.p d) (p : List (Edge C.p)) :
    Gmap C (decorate C a n) p=cachedGain p a := rfl

private theorem packet_no_cache (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (a : A C) (n : Noise C.p d) :
    readPacket C k cfg (decorate C a n)=readPacket C k cfg n := by
  refine Prod.ext ?_ ?_
  · funext j z
    let t := (refList C k cfg j).get z
    have ht : t∈refList C k cfg j := List.get_mem _ _
    have hRole : t.2≠.physical := by
      unfold refList at ht
      cases e : referCfg cfg (rowAt cfg j).1 with
      | none => simp only [e,Option.map_none,Option.getD_none,List.not_mem_nil] at ht
      | some c =>
        simp only [e,Option.map_some,Option.getD_some] at ht
        exact ColdStartV13.VisitGaussianOffTreeTapePull.noncached _ t ht
    change toLp 2 (decorate C a n t.1 t.2)=toLp 2 (n t.1 t.2)
    cases hr : t.2 with
    | physical => exact False.elim (hRole hr)
    | auxiliary => simp only [decorate,cacheNoise]
    | shift => simp only [decorate,cacheNoise]
  · rfl

private theorem prefix_meas (C : Data d) (j : ℕ) (p : List (Edge C.p)) :
    Measurable (fun q : A C×(Fin j→E)=>prefixRead (n:=C.k/2-1) q.2 p) := by
  classical
  unfold prefixRead
  cases h : parse C.p p with
  | none => exact measurable_const
  | some x =>
    by_cases hi : (levels C.p (C.k/2-1)).idxOf x<j
    · simp only [hi,dite_eq_left]
      exact (measurable_pi_apply (⟨_,hi⟩ : Fin j)).comp measurable_snd
    · simp only [hi]
      exact measurable_const

structure MarkFamily (C : Data d) (B : ClockBank d) (X : E) (hN : 0<count C) where
  mark : (j:ℕ)→(A C×(Fin j→E))×T C hN j→E
  measurable_mark : ∀j,Measurable (mark j)
  fiber : ∀ j h,(P C hN j).map (fun z=>mark j (h,z))=γ
  same : ∀ j (hj:j<count C) a (w:Fin j→E) n,
    (∀ i : Fin j,w i=Wmap C B (decorate C a n) X (rootDraw C a)
       (addr (nodeAt C ⟨i.val,i.isLt.trans hj⟩))) →
    mark j ((a,w),readPacket C (rankAt C (slotAt C hN j)) (cfgAt C (slotAt C hN j)) n)=
      Wmap C B (decorate C a n) X (rootDraw C a) (addr (nodeAt C ⟨j,hj⟩))

set_option maxHeartbeats 440000 in
/-- Construct the entire deterministic chronological family. Each local
push law comes from the true original reference subtrees; each realized
output uses precisely the same cache and elementary draws. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) (X : E)
    (hN : 0<count C) : Nonempty (MarkFamily C B X hN) := by
  classical
  have hjoint (j : ℕ) :
      let b := nodeAt C (slotAt C hN j)
      let s := fun h : A C×(Fin j→E)=>replay C X (rootDraw C h.1)
        (prefixRead (n:=C.k/2-1) h.2) (fun p=>cachedGain p h.1) b.1 b.2
      ∃ m : (A C×(Fin j→E))×T C hN j→E,Measurable m ∧
        (∀ h,(P C hN j).map (fun z=>m (h,z))=γ) ∧
        ∀ h n,m (h,readPacket C (rankAt C (slotAt C hN j)) (cfgAt C (slotAt C hN j)) n)=
          (step C B n (rankAt C (slotAt C hN j)) (s h)).W := by
    intro b s
    have hmem : b∈levels C.p (C.k/2-1) := List.get_mem _ _
    have hLen := (levels_mem b).mp hmem
    have hL : b.2.length<C.k/2 := hLen.2.trans_le (Nat.sub_le _ _)
    have hF := replay_family C X (fun h : A C×(Fin j→E)=>rootDraw C h.1)
      ((readBlock (rootSlot C.p (C.k/2))).continuous.measurable.comp measurable_fst)
      (fun p h=>prefixRead (n:=C.k/2-1) h.2 p) (fun p h=>cachedGain p h.1)
      (prefix_meas C j) (fun p=>(gain_measurable p).comp measurable_fst)
      b.1 b.2 hL
    have hk : C.k/2-(b.2.length+1)=rankAt C (slotAt C hN j)+1 := by
      change C.k/2-(b.2.length+1)=C.k/2-(b.2.length+2)+1
      omega
    rw [hk] at hF
    exact VisitGaussianV0704Step03PhysicalPacket.actual C B bank s hF.1 hF.2
  choose m hm hLaw hActual using hjoint
  refine ⟨⟨m,hm,hLaw,?_⟩⟩
  intro j hj a w n hw
  let v := nodeAt C (slotAt C hN j)
  let n' := decorate C a n
  have atEq : slotAt C hN j=⟨j,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
  have hB : v∈levels C.p (C.k/2-1) := List.get_mem _ _
  have hAtV : v=nodeAt C ⟨j,hj⟩ := congrArg (nodeAt C) atEq
  have hIdx : (levels C.p (C.k/2-1)).idxOf v=j := by
    rw [hAtV]
    exact List.get_idxOf (levels_nodup C.p (C.k/2-1))
      (⟨j,hj⟩ : Fin (levels C.p (C.k/2-1)).length)
  have hL : v.2.length<C.k/2 :=
    ((levels_mem v).mp hB).2.trans_le (Nat.sub_le _ _)
  have hReplay := VisitGaussianPhysicalPrefixReplay.current C B n' X (rootDraw C a)
    (C.k/2-1) j hj v hB hIdx hL w hw
  have hSame := hActual j (a,w) n'
  rw [packet_no_cache C _ _ a n] at hSame
  change m j ((a,w),readPacket C _ _ n)=_ 
  rw [hSame]
  have hEq : (fun p=>cachedGain p a)=Gmap C n' := by
    funext p
    exact (decorate_gain C a n p).symm
  change (step C B n' (rankAt C (slotAt C hN j))
      (replay C X (rootDraw C a) (prefixRead (n:=C.k/2-1) w)
        (fun p=>cachedGain p a) v.1 v.2)).W =
    Wmap C B n' X (rootDraw C a) (addr (nodeAt C ⟨j,hj⟩))
  rw [hEq,hReplay,←hAtV]
  change mark C B n' X (rootDraw C a) v.1 v.2 =
    Wmap C B n' X (rootDraw C a) (nodePath v.1 v.2)
  exact (Wmap_node C B n' X (rootDraw C a) v.1 v.2).symm

end
end ColdStartV13.VisitGaussianV0704Step09Chronology
#print axioms ColdStartV13.VisitGaussianV0704Step09Chronology.actual
