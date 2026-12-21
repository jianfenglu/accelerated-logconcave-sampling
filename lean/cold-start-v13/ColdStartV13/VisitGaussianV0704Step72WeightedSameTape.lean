import ColdStartV13.VisitGaussianV0704Step71ScheduledGeometry
import ColdStartV13.VisitScheduledAccuracy

namespace ColdStartV13.VisitGaussianV0704Step72WeightedSameTape
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeReturnRMS (Priced)
open ColdStartV13.VisitGaussianV0704Step16PairedTree
open ColdStartV13.VisitGaussianV0704Step17FixedTrace (Entry)
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS (rank)
open ColdStartV13.VisitGaussianV0704Step57WeightedReturns (Budget bw Rerr)
open ColdStartV13.VisitGaussianV0704Step58FixedCoefficientArray (Port beta scaleAt padded_l1)
open ColdStartV13.VisitGaussianV0704Step61NativeCreatorRMS (Δ sourceRef)
open ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches (M)
open ColdStartV13.VisitGaussianV0704Step69TerminalDisplacement (displacement)
open ColdStartV13.VisitGaussianV0704Step70LiteralLeafPrice (grad grad_lip r)
open ColdStartV13.VisitGaussianV0704Step71ScheduledGeometry
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRMS (rms)
open MeasureTheory Finset WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "μ" => baseMeasure d

abbrev Leaf (C : Data d) (B : ClockBank d) := {j : I C B // rank j=0}
abbrev IsPhysical {C : Data d} {B : ClockBank d} (j : Leaf C B) : Prop :=
  ((nominal C B).get j.val).2.2.exec.task=.physical

private theorem initial_index (C : Data d) (B : ClockBank d) : Nonempty (I C B) := by
  let i := firstRoot C.p
  have hi : i∈rootIndices C.p := by
    simp only [rootIndices,List.mem_filter,List.mem_finRange,decide_eq_true_eq,true_and]
    exact firstRoot_interior C.p1
  let g : Vec d→Vec d := fun _=>0
  let n : Noise C.p d := fun _ _=>0
  let s := VisitGaussianV0704Step16PairedTree.root C (0:E) (0:E) .physical i
  have hc : (⟨C.k/2-1,0,s⟩ : Entry C)∈
      VisitGaussianV0704Step16PairedTree.trace C B g n (C.k/2-1) 0 s := by
    exact VisitGaussianV0704Step38FixedChildIndex.trace_root C B g n (C.k/2-1) 0 s
  have hp : (⟨C.k/2-1,0,s⟩ : Entry C)∈nominal C B := List.mem_flatMap.mpr ⟨i,hi,hc⟩
  obtain ⟨j,_⟩:=List.mem_iff_get.mp hp
  exact ⟨j⟩

private theorem leaf_nonempty {C : Data d} {B : ClockBank d} {g : Vec d→Vec d}
    {X P : E} {t : ℕ} {g₁ g₂ : ℝ} (W : Budget C B g X P t g₁ g₂) : Nonempty (Leaf C B) := by
  obtain ⟨j⟩:=initial_index C B
  have h (n : ℕ) : ∀ j : I C B,rank j=n→Nonempty (Leaf C B) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases hz : rank v=0
      · exact ⟨⟨v,hz⟩⟩
      · have hp : 0<rank v := Nat.pos_of_ne_zero hz
        have hm := W.mass v hp
        have hne : (W.child v).Nonempty := by
          by_contra hh
          have e : W.child v=∅ := Finset.not_nonempty_iff_eq_empty.mp hh
          simp only [e,Finset.sum_empty,zero_ne_one] at hm
        obtain ⟨u,hu⟩:=hne
        have hik := (W.branch v u hu).2.1
        exact ih (rank u) (by omega) u rfl
  exact h (rank j) j rfl

set_option maxHeartbeats 690000 in
/-- Original weighted maximum of all native physical and auxiliary
terminals. Every affine coefficient, comparison return, and creator
chain was constructed on the same source realization; no numerical
fit or fresh-kernel premise is carried by this final consumer. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (cost : Priced.{0} C B 8) (hmode₀ : ∀ y,C.U 0≤C.U y)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) :
    ∀ j : Leaf C B,IsPhysical j →
      rms μ (displacement C B (grad C) X P t g₁ g₂ j.val)≤(Precision.ε₀ C.A C.k)^3*M X P ∧
      Rerr C B (grad C) X P t g₁ g₂ j.val≤(Precision.ε₀ C.A C.k)^3*M X P := by
  classical
  let g := grad C
  have hg := grad_lip C
  obtain ⟨W⟩:=VisitGaussianV0704Step57WeightedReturns.actual C B bank cost g hg X P t g₁ g₂
  obtain ⟨N⟩:=VisitGaussianV0704Step61NativeCreatorRMS.actual C B bank g hg X P t g₁ g₂ W
  let : Nonempty (Leaf C B) := leaf_nonempty W
  let b := bw (C:=C) (B:=B)
  let err := Rerr C B g X P t g₁ g₂
  let Y := fun j : Leaf C B=>rms μ (displacement C B g X P t g₁ g₂ j.val)
  have hA90 : 90≤C.A := by have := C.hA;omega
  have hK : 224≤C.k := by have := C.cut; nlinarith
  have hm : 1≤M X P := by unfold M;linarith [norm_nonneg X,norm_nonneg P,Real.sqrt_nonneg (d:ℝ)]
  have ep : (base C)⁻¹=Precision.ε₀ C.A C.k :=
    (Precision.ε₀_dyadic C.k16 (rfl : C.k=2^C.s)).symm
  have hq : 0<C.q := C.frame.q_pos
  have h4 := Precision.four_dvd C.k16 (rfl : C.k=2^C.s)
  have HL (j : Leaf C B) := VisitGaussianV0704Step70LiteralLeafPrice.actual C B bank hmode₀ X P t g₁ g₂ N j.val j.property
  have h := VisitScheduledAccuracy.source_weighted_maximum
    (A₀:=C.A) (K:=C.k) (H:=C.k/2) (bExp:=18) (qExp:=5) (fExp:=4)
    (CB:=(C.q^18)⁻¹) (CQ:=(C.q^5)⁻¹) (CF:=(C.q^4)⁻¹) (M:=M X P)
    (fun j : Leaf C B=>j.val) IsPhysical rank N.level N.parent W.child b scaleAt err
    (Δ C B g X P t g₁ g₂) W.ω beta (sourceRef N.ref) Y (fun j=>r j.val)
    C.k16 h4 (by omega) (Nat.div_le_self _ _) (rank_bound C B) N.level_bound
    (by positivity) (by positivity) (by positivity) hm
  exact h (by change 55≤C.A;omega) (by change 224≤C.k;exact hK)
    le_rfl le_rfl le_rfl (scheduled_scope C B) (fun v hv=>⟨⟨v,hv⟩,rfl⟩)
    (fun j=>lpNorm_nonneg) (fun j hj=>physical C B j.val j.property hj)
    W.branch W.mass (fun j hj=>ep ▸ W.bound j hj) (padded_l1 C B) (origin N)
    N.root N.earlier N.shift (fun j=>(HL j).1) (fun j=>(HL j).2.2) (fun j=>(HL j).2.1)

/-- Select only one genuine original off-tree bank before entering
the full traversal. No witness is reselected at a terminal. -/
theorem bank :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A→
      ∃ B : ClockBank d,VisitGaussianOffTreeHistoryState.GenuineBank C B ∧ ∀ (_hmode₀ : ∀ y,C.U 0≤C.U y)
        (X P : Space d) (t : ℕ) (g₁ g₂ : ℝ) (j : Leaf C B),IsPhysical j →
          rms (baseMeasure d) (displacement C B (grad C) X P t g₁ g₂ j.val)≤(Precision.ε₀ C.A C.k)^3*M X P ∧
          Rerr C B (grad C) X P t g₁ g₂ j.val≤(Precision.ε₀ C.A C.k)^3*M X P := by
  obtain ⟨Amin,H⟩:=VisitGaussianOffTreeReturnRMS.bank.{0} 8
  refine ⟨Amin,?_⟩
  intro d C ha
  obtain ⟨B,hB,hCost⟩:=H C ha
  exact ⟨B,hB,actual C B hB hCost⟩

end
end ColdStartV13.VisitGaussianV0704Step72WeightedSameTape
#print axioms ColdStartV13.VisitGaussianV0704Step72WeightedSameTape.actual
#print axioms ColdStartV13.VisitGaussianV0704Step72WeightedSameTape.bank
