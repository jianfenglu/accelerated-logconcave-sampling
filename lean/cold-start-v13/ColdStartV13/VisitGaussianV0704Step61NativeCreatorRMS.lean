import ColdStartV13.VisitGaussianV0704Step60NativeDiscrepancy

open private ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry
  from ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
namespace ColdStartV13.VisitGaussianV0704Step61NativeCreatorRMS
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeReferenceMass (rowAt)
open ColdStartV13.VisitGaussianCreatorBlockScale
open ColdStartV13.VisitGaussianCreatorCausalRank (depth depth_zero depth_parent depth_le)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step19CreatorDiscrepancy (implReturn compReturn)
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
open ColdStartV13.VisitGaussianV0704Step55FixedCreatorParent (anchor)
open ColdStartV13.VisitGaussianV0704Step57WeightedReturns (Budget bw Rerr)
open ColdStartV13.VisitGaussianV0704Step58FixedCoefficientArray
open ColdStartV13.VisitGaussianV0704Step60NativeDiscrepancy (datum)
open ColdStartV13.VisitScales WithLp MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRMS (rms)
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

abbrev sourceRef {C : Data d} {B : ClockBank d} (r : (j : I C B)→Local j→I C B)
    (_ : I C B) (i : Port C B) : I C B :=
  r i.1 i.2

abbrev Δ (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) : ℝ :=
  rms (baseMeasure d) (datum C B g X P t g₁ g₂ j)

/-- Shared scalar weighted-max inputs. The source reference array is
selected before any realization; each row's actual parent is
selected separately from its saved creator key, not its call depth. -/
structure Native (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) where
  ref : (j : I C B)→Local j→I C B
  parent : I C B→I C B
  level : I C B→ℕ
  level_bound : ∀j,level j≤C.k/2
  rank_ref : ∀ j,0<rank j → ∀ i,rank (ref j i)+1=rank j
  origin : ∀ j,0<rank j → ∀ i,∃ s,0<s ∧ s≤cap C.q ∧ U C.q s≤scaleAt j ∧
    scaleAt (ref j i)≤VisitScales.V C.q s
  finite : ∀j,MemLp (datum C B g X P t g₁ g₂ j) 2 (baseMeasure d)
  root : ∀j,level j=0→Δ C B g X P t g₁ g₂ j≤0
  earlier : ∀j,0<level j→level (parent j)+1=level j ∧ bw (parent j)≤bw j
  shift : ∀j,0<level j→Δ C B g X P t g₁ g₂ j≤Δ C B g X P t g₁ g₂ (parent j)+
    ∑ i : Port C B,|beta (parent j) i| * Rerr C B g X P t g₁ g₂ (sourceRef ref (parent j) i)

set_option maxHeartbeats 650000 in
/-- Build the original creator chain independently of any convergence
bound on the comparison. The only quantitative input is the exact
native same-tape return budget (which has its own forward moments).
No external square-integrability premise on the formal difference. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (budget : Budget C B g X P t g₁ g₂) :
    Nonempty (Native C B g X P t g₁ g₂) := by
  classical
  have refRows (j : I C B) : ∃ R : Local j→I C B,0<rank j→
      (∀ i,rank (R i)+1=rank j) ∧
      (∀ i,∃ s,0<s ∧ s≤cap C.q ∧ U C.q s≤scaleAt j ∧ scaleAt (R i)≤VisitScales.V C.q s) ∧
      ∀ w i,let ad:=(rowAt ((nominal C B).get j).2.2.exec i).1
        let x:=ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w
        implReturn C g (CNoise C P t g₁ g₂ w) (rank j-1) x.2.2.exec ad-
          compReturn C B (CNoise C P t g₁ g₂ w) (rank j-1) x.2.2.cmp ad=
          err C B g X P t g₁ g₂ (R i) w := by
    by_cases Hj : 0<rank j
    · obtain ⟨R,hR⟩:=VisitGaussianV0704Step58FixedCoefficientArray.reference C B bank g X P t g₁ g₂ j Hj
      exact ⟨R,fun _=>hR⟩
    · exact ⟨fun _=>j,fun hj=>(Hj hj).elim⟩
  choose ref refs using refRows
  let birth := fun j : I C B=>(anchor C B g X P t g₁ g₂ j).2.2.stamp.current
  let F := datum C B g X P t g₁ g₂
  let R := Rerr C B g X P t g₁ g₂
  have birthRows (j : I C B) : ∃ m : I C B,birth j≠none→ rank j<rank m ∧ bw m≤bw j ∧
      ∀w,‖F j w‖≤‖F m w‖+∑ i : Local m,|c m i| * ‖err C B g X P t g₁ g₂ (ref m i) w‖ := by
    cases e : birth j with
    | none => exact ⟨j,fun h=>(h rfl).elim⟩
    | some b =>
      obtain ⟨m,hr,hbw,H⟩:=
        VisitGaussianV0704Step60NativeDiscrepancy.successor C B bank g hg X P t g₁ g₂ j e
      exact ⟨m,fun _=>⟨hr,hbw,H (ref m) (refs m (by omega)).2.2⟩⟩
  choose p hP using birthRows
  let parent := fun j : I C B=>if birth j=none then none else some (p j)
  let pathDepth := fun j : I C B=>(label ((nominal C B).get j)).path.length
  have hRank (j : I C B) : rank j+pathDepth j=C.k/2 := rank_path ((nominal C B).get j)
  have hDec {j m : I C B} (h : parent j=some m) : pathDepth m<pathDepth j := by
    have hb : birth j≠none := by
      intro he
      simp only [parent,he,ite_true,reduceCtorEq] at h
    have hp : p j=m := by simpa only [parent,hb,ite_false,Option.some.injEq] using h
    have r := (hP j hb).1
    rw [hp] at r
    have h₁:=hRank j
    have h₂:=hRank m
    omega
  let L := depth pathDepth parent @hDec
  have hL (j : I C B) : L j≤C.k/2 := by
    exact (depth_le pathDepth parent @hDec j).trans (by have := hRank j;omega)
  have hWeighted (j : I C B) (hj : birth j≠none) (hf : MemLp (F (p j)) 2 (baseMeasure d)) :
      MemLp (F j) 2 (baseMeasure d) ∧ Δ C B g X P t g₁ g₂ j≤
        Δ C B g X P t g₁ g₂ (p j)+∑ i : Local (p j),|c (p j) i| * R (ref (p j) i) :=
    VisitGaussianV0704Step59PointwiseToL2.price (baseMeasure d) (c (p j))
      (fun i=>err C B g X P t g₁ g₂ (ref (p j) i)) (F (p j)) (F j)
      (fun i=>budget.finite (ref (p j) i)) hf
      (VisitGaussianV0704Step60NativeDiscrepancy.measurable C B bank g hg X P t g₁ g₂ j)
      (hP j hj).2.2
  have hZero (j : I C B) (hj : birth j=none) : F j=0 :=
    VisitGaussianV0704Step60NativeDiscrepancy.root_zero C B bank g hg X P t g₁ g₂ j hj
  have hFinite (k : ℕ) : ∀ j,L j=k→MemLp (F j) 2 (baseMeasure d) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj
      by_cases HB : birth j=none
      · rw [hZero j HB]
        exact MemLp.zero'
      · have hPar : parent j=some (p j) := ite_eq_right HB
        have hk : L j=L (p j)+1 := depth_parent pathDepth parent @hDec hPar
        exact (hWeighted j HB (ih (L (p j)) (by omega) (p j) rfl)).1
  refine ⟨⟨ref,p,L,hL,(fun j hj=>(refs j hj).1),(fun j hj=>(refs j hj).2.1),
    (fun j=>hFinite (L j) j rfl),?_,?_,?_⟩⟩
  · intro j hj
    have HB : birth j=none := by
      by_contra H
      have hh : L j=L (p j)+1 := depth_parent pathDepth parent @hDec (ite_eq_right H)
      omega
    change rms (baseMeasure d) (F j)≤0
    rw [hZero j HB]
    change lpNorm (0 : Realization d→E) 2 (baseMeasure d)≤0
    exact le_of_eq (lpNorm_zero 2 (baseMeasure d))
  · intro j hj
    have HB : birth j≠none := by
      intro H
      have hh : L j=0 := depth_zero pathDepth parent @hDec j (ite_eq_left H)
      omega
    exact ⟨(depth_parent pathDepth parent @hDec (ite_eq_right HB)).symm,(hP j HB).2.1⟩
  · intro j hj
    have HB : birth j≠none := by
      intro H
      have hh : L j=0 := depth_zero pathDepth parent @hDec j (ite_eq_left H)
      omega
    have hPos : 0<rank (p j) := by have := (hP j HB).1;omega
    rw [pad_sum (p j) hPos (fun i=>R (sourceRef ref (p j) i))]
    exact (hWeighted j HB (hFinite (L (p j)) (p j) rfl)).2

end
end ColdStartV13.VisitGaussianV0704Step61NativeCreatorRMS
#print axioms ColdStartV13.VisitGaussianV0704Step61NativeCreatorRMS.actual
