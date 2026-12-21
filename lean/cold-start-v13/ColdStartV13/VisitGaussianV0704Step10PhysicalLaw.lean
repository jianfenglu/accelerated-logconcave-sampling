import ColdStartV13.VisitGaussianV0704Step09Chronology
import ColdStartV13.VisitGaussianPhysicalTapeGroup

namespace ColdStartV13.VisitGaussianV0704Step10PhysicalLaw
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianV0704Step03PhysicalPacket ColdStartV13.VisitGaussianV0704Step06JointCache
open ColdStartV13.VisitGaussianV0704Step07PacketProduct ColdStartV13.VisitGaussianV0704Step09Chronology
open ColdStartV13.VisitGaussianPhysicalFiniteMarks ColdStartV13.VisitGaussianPhysicalTapeGroup
open ColdStartV13.VisitGaussianPhysicalLabels ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitGaussianSupply
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

theorem count_pos (C : Data d) : 0<count C := by
  have hi : firstRoot C.p∈rootIndices C.p := by
    simp only [rootIndices,List.mem_filter,List.mem_finRange,decide_eq_true_eq,true_and]
    exact firstRoot_interior C.p1
  have hk : (0:ℕ)<C.k/2-1 := by have := C.k16;omega
  have h : (firstRoot C.p,[])∈published C :=
    (levels_mem (firstRoot C.p,[])).mpr ⟨hi,hk⟩
  exact List.length_pos_of_ne_nil (List.ne_nil_of_mem h)

/-- The entered cache and only original private packets, represented
as the dependent finite prefix used in chronological replay. -/
def fromPacket (C : Data d) (hN : 0<count C) (n : ℕ)
    (a : A C) (t : ForestPacket C) : Tape (A C) (T C hN) n :=
  group n (a,fun j=>t (slotAt C hN j.val))

private theorem packet_probability (C : Data d) (i : I C) :
    IsProbabilityMeasure (packetMeasure C (rankAt C i) (cfgAt C i)) := by
  unfold packetMeasure
  infer_instance

private theorem packet_reindex (C : Data d) (hN : 0<count C) :
    MeasurePreserving (fun t : ForestPacket C=>fun j : Fin (count C)=>t (slotAt C hN j.val))
      (Measure.pi (fun i : I C=>packetMeasure C (rankAt C i) (cfgAt C i)))
      (Measure.pi (fun j : Fin (count C)=>P C hN j.val)) := by
  let : ∀ i : I C,SigmaFinite (packetMeasure C (rankAt C i) (cfgAt C i)) := by
    intro i
    let : IsProbabilityMeasure (packetMeasure C (rankAt C i) (cfgAt C i)) := packet_probability C i
    infer_instance
  let e : I C ≃ I C :=
    { toFun := fun i=>slotAt C hN i.val
      invFun := id
      left_inv := fun i=>Fin.ext (Nat.mod_eq_of_lt i.isLt)
      right_inv := fun i=>Fin.ext (Nat.mod_eq_of_lt i.isLt) }
  let g := MeasurableEquiv.piCongrLeft (fun i : I C=>Packet C (rankAt C i) (cfgAt C i)) e
  exact MeasurePreserving.symm g (measurePreserving_piCongrLeft
    (fun i : I C=>packetMeasure C (rankAt C i) (cfgAt C i)) e)

private theorem group_whole (C : Data d) (hN : 0<count C) (μ : Measure (A C)) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun q : A C×ForestPacket C=>fromPacket C hN (count C) q.1 q.2)
      (μ.prod (Measure.pi (fun i : I C=>packetMeasure C (rankAt C i) (cfgAt C i))))
      (tapeMeasure μ (P C hN) (count C)) := by
  let : ∀j,IsProbabilityMeasure (P C hN j) := by
    intro j
    unfold P packetMeasure
    infer_instance
  let : ∀ i : I C,IsProbabilityMeasure (packetMeasure C (rankAt C i) (cfgAt C i)) :=
    packet_probability C
  let R := (MeasurePreserving.id μ).prod (packet_reindex C hN)
  let G : MeasurePreserving (group (H:=A C) (T:=T C hN) (count C)) _ _ :=
    ⟨group_measurable (count C),group_law μ (P C hN) (count C)⟩
  exact G.comp R

/-- Each deterministic prefix value is precisely the mark of the
actual native physical renderer on this same source realization. -/
theorem native_prefix (C : Data d) (B : ClockBank d) (X : E) (hN : 0<count C)
    (M : MarkFamily C B X hN) (a : A C) (n : Noise C.p d) (j : ℕ) (hj : j≤count C) :
    let t : ForestPacket C:=fun i=>readPacket C (rankAt C i) (cfgAt C i) n
    let out := replay M.mark j (fromPacket C hN j a t)
    out.1=a ∧ ∀i : Fin j,out.2 i=
      Wmap C B (decorate C a n) X (rootDraw C a) (addr (nodeAt C ⟨i.val,i.isLt.trans_le hj⟩)) := by
  intro t out
  induction j with
  | zero => exact ⟨rfl,isEmptyElim⟩
  | succ j ih =>
    have hj' : j<count C := hj
    let prev := replay M.mark j (fromPacket C hN j a t)
    have hPrev := ih hj'.le
    have hstep : out=appendMark j (prev,M.mark j (prev,t (slotAt C hN j))) := rfl
    have hCoord := appendMark_coordinates j (prev,M.mark j (prev,t (slotAt C hN j)))
    rw [hstep]
    refine ⟨hCoord.1.trans hPrev.1,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun b=>?_) i
    · rw [hCoord.2.1]
      have hm : M.mark j (prev,t (slotAt C hN j))=
          M.mark j ((a,prev.2),readPacket C (rankAt C (slotAt C hN j)) (cfgAt C (slotAt C hN j)) n) := by
        have e : prev=(a,prev.2) := Prod.ext hPrev.1 rfl
        exact congrArg (fun h=>M.mark j (h,t (slotAt C hN j))) e
      rw [hm]
      exact M.same j hj' a prev.2 n hPrev.2
    · exact (hCoord.2.2 b).trans (hPrev.2 b)

/-- Original manuscript physical W assertion, conditional on the
unchanged prepared projected Gaussian cache, in the exact published
projection order and on the original elementary source. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) (X : E)
    (t : ℕ) (g₁ g₂ : ℝ) (mom : Vec d) :
    let J:=lift (d:=d) (actualDirection C.p (C.k/2) g₁ g₂)
    let μ:=(stdGaussian (A C)).map (replaceProjection J (toLp 2 mom))
    HasLaw (fun w : Realization d=>
      let a := conditionedPhysicalArray C.p (C.k/2) t g₁ g₂ mom w
      let n := ((VisitGaussianSupply.source w).step C.p t).fresh
      (a,fun i : I C=>Wmap C B (decorate C a n) X (rootDraw C a) (addr (nodeAt C i))))
      (μ.prod (Measure.pi fun _ : I C=>γ)) (baseMeasure d) := by
  intro J μ
  let hN := count_pos C
  obtain ⟨M⟩:=VisitGaussianV0704Step09Chronology.actual C B bank X hN
  have hμ : Measurable (replaceProjection J (toLp 2 mom)) := by unfold replaceProjection;fun_prop
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hμ.aemeasurable).2 inferInstance
  let : ∀j,IsProbabilityMeasure (P C hN j) := by
    intro j
    unfold P packetMeasure
    infer_instance
  let F := fun q : A C×ForestPacket C=>replay M.mark (count C) (fromPacket C hN (count C) q.1 q.2)
  have hF : MeasurePreserving F
      (μ.prod (Measure.pi (fun i : I C=>packetMeasure C (rankAt C i) (cfgAt C i))))
      (μ.prod (Measure.pi fun _ : I C=>γ)) :=
    (show MeasurePreserving (replay M.mark (count C)) _ _
      from ⟨replay_measurable M.mark M.measurable_mark _,
        replay_product μ (P C hN) γ M.mark M.measurable_mark M.fiber _⟩).comp (group_whole C hN μ)
  have H := hF.hasLaw.comp (VisitGaussianV0704Step07PacketProduct.actual C t g₁ g₂ mom)
  have hp w : F (conditionedPhysicalArray C.p (C.k/2) t g₁ g₂ mom w,
        fun i : I C=>readPacket C (rankAt C i) (cfgAt C i) ((VisitGaussianSupply.source w).step C.p t).fresh) =
      (conditionedPhysicalArray C.p (C.k/2) t g₁ g₂ mom w,fun i : I C=>
        let a:=conditionedPhysicalArray C.p (C.k/2) t g₁ g₂ mom w
        let n:=((VisitGaussianSupply.source w).step C.p t).fresh
        Wmap C B (decorate C a n) X (rootDraw C a) (addr (nodeAt C i))) := by
    have e := native_prefix C B X hN M (conditionedPhysicalArray C.p (C.k/2) t g₁ g₂ mom w)
      ((VisitGaussianSupply.source w).step C.p t).fresh (count C) le_rfl
    exact Prod.ext e.1 (funext e.2)
  exact (funext hp) ▸ H

end
end ColdStartV13.VisitGaussianV0704Step10PhysicalLaw
#print axioms ColdStartV13.VisitGaussianV0704Step10PhysicalLaw.native_prefix
#print axioms ColdStartV13.VisitGaussianV0704Step10PhysicalLaw.actual
