import ColdStartV13.VisitGaussianV0704Step56IndexedReferenceReturns
import ColdStartV13.VisitGaussianV0704Step57WeightedReturns

open private ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout
  from ColdStartV13.VisitGaussianV0704Step34CursorTrace
open private ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry
  from ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
namespace ColdStartV13.VisitGaussianV0704Step58FixedCoefficientArray
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianCreatorBlockScale ColdStartV13.VisitErrorWeights ColdStartV13.VisitScales
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step19CreatorDiscrepancy ColdStartV13.VisitGaussianV0704Step34CursorTrace
open ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS ColdStartV13.VisitGaussianV0704Step54ForestCertificate
open ColdStartV13.VisitGaussianV0704Step56IndexedReferenceReturns ColdStartV13.VisitGaussianV0704Step57WeightedReturns
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open Finset
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

abbrev Local {C : Data d} {B : ClockBank d} (j : I C B) :=
  Ref ((nominal C B).get j).2.2.exec
abbrev Port (C : Data d) (B : ClockBank d) := Σ j : I C B,Local j

def c {C : Data d} {B : ClockBank d} (j : I C B) (l : Local j) : ℝ :=
  (rowAt ((nominal C B).get j).2.2.exec l).2

def scaleAt {C : Data d} {B : ClockBank d} (j : I C B) :=
  τ ((nominal C B).get j).2.2.exec.row

/-- Common finite padding for different call-local coefficient arrays.
Actual terminal B_i is used in the terminal displacement. It has no
return recurrence at rank zero, so the padded return-ports are empty
there. No internal coefficient is removed or copied. -/
def beta {C : Data d} {B : ClockBank d} (j : I C B) (a : Port C B) : ℝ :=
  if a.1=j ∧ 0<rank j then c a.1 a.2 else 0

theorem pad_sum {C : Data d} {B : ClockBank d} (j : I C B) (h : 0<rank j)
    (f : Port C B→ℝ) :
    (∑ a,|beta j a| * f a) = ∑ i : Local j,|c j i| * f ⟨j,i⟩ := by
  classical
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [beta,h,and_true,ite_true]
  · intro v _ hv
    apply Finset.sum_eq_zero
    intro i _
    simp only [beta,h,and_true,hv,ite_false,abs_zero,zero_mul]
  · intro hn
    exact False.elim (hn (Finset.mem_univ j))

/-- Literal active coefficients, including those of the terminal
execution, satisfy the source q⁻¹⁸ budget. -/
theorem actual_l1 (C : Data d) (B : ClockBank d) (j : I C B) :
    (∑ i : Local j,|c j i|)≤(C.q^18)⁻¹*scaleAt j := by
  let v:=((nominal C B).get j).2.2
  let g : Vec d→Vec d := fun _=>0
  let n : Noise C.p d := fun _ _=>0
  have h : ((nominal C B).get j)∈forest C B g n 0 0 := List.get_mem _ _
  have H := actual C B g n 0 0 _ h
  have hr := v.hStamp
  have hReady : Ready C _ _ v.stamp.cfg := hr.symm ▸ v.hCmp
  have hp := VisitGaussianV0704Step22ScheduledCoefficient.actual C hReady H.origin H.coeff
  have hL : layout v.stamp.cfg=layout v.exec := by rw [hr,v.hLayout]
  have hA := VisitGaussianOffTreeLayout.active hL
  have hτ : τ v.stamp.cfg.row=τ v.exec.row := by
    have hvR : v.stamp.cfg.row.radius=v.exec.row.radius := congrArg (Label.r ∘ Layout.row) hL
    have hvD : v.stamp.cfg.row.speed=v.exec.row.speed := congrArg (Label.δ ∘ Layout.row) hL
    unfold τ
    rw [hvR,hvD]
  change (∑ i : Ref v.stamp.cfg,|(rowAt v.stamp.cfg i).2|)≤_ at hp
  have hh : (∑ i : Ref v.stamp.cfg,|(rowAt v.stamp.cfg i).2|)=(∑ i : Local j,|c j i|) := by
    unfold Ref rowAt c
    rw [hA]
    rfl
  simpa only [hh,hτ,scaleAt,v] using hp

theorem padded_l1 (C : Data d) (B : ClockBank d) (j : I C B) :
    (∑ a,|beta j a|)≤(C.q^18)⁻¹*scaleAt j := by
  by_cases h : 0<rank j
  · have H := pad_sum j h (fun _=>1)
    simp only [mul_one] at H
    rw [H]
    exact actual_l1 C B j
  · have hx : 0≤scaleAt j := by
      let v:=((nominal C B).get j).2.2
      have hV:=valid C v.hExec
      exact mul_nonneg (VisitGaussianOffTreeSolve.radius_pos C hV).le
        ((by norm_num : (0:ℝ)≤1/2).trans hV.speed)
    simp only [beta,h,and_false,ite_false,abs_zero,Finset.sum_const_zero]
    positivity

set_option maxHeartbeats 410000 in
/-- Actual indexed reference transfer and original reference weights
from precisely the nonzero native row at each positive-rank caller. -/
theorem reference (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) (h : 0<rank j) :
    ∃ ref : Local j→I C B,
      (∀ i,rank (ref i)+1=rank j) ∧
      (∀ i,∃ s,0<s ∧ s≤cap C.q ∧ U C.q s≤scaleAt j ∧ scaleAt (ref i)≤V C.q s) ∧
      ∀ w i,let a:=(rowAt ((nominal C B).get j).2.2.exec i).1
        let x:=ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w
        implReturn C g (CNoise C P t g₁ g₂ w) (rank j-1) x.2.2.exec a-
          compReturn C B (CNoise C P t g₁ g₂ w) (rank j-1) x.2.2.cmp a=
          err C B g X P t g₁ g₂ (ref i) w := by
  obtain ⟨k,b,W,hW⟩:=VisitGaussianV0704Step35FixedHistoryIndex.actual C B bank g X P t g₁ g₂ j
  let w₀ : Realization d := fun _=>0
  have hr := rank_actual C B g (CNoise C P t g₁ g₂ w₀) X (CRoot C P t g₁ g₂ w₀) j
  rw [hW w₀] at hr
  change k=rank j at hr
  have hk : 0<k := hr.symm ▸ h
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨A⟩:=VisitGaussianV0704Step56IndexedReferenceReturns.actual C B bank g W X j hW
  have hL := at_label C B g (CNoise C P t g₁ g₂ w₀) X (CRoot C P t g₁ g₂ w₀) j
  rw [hW w₀] at hL
  have hActive : activeRefs W.cfg.row=activeRefs ((nominal C B).get j).2.2.exec.row :=
    VisitGaussianOffTreeLayout.active ((ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout W w₀).symm.trans hL)
  let ix : Local j→Ref W.cfg := fun i=>i.cast (congrArg List.length hActive.symm)
  have hRow (i : Local j) : rowAt W.cfg (ix i)=rowAt ((nominal C B).get j).2.2.exec i := by
    unfold rowAt ix
    have h := congrArg (fun l : List (Addr C.p×ℝ)=>l[i.val]?) hActive
    rw [List.getElem?_eq_getElem (show i.val<(activeRefs W.cfg.row).length by rw [hActive];exact i.isLt),
      List.getElem?_eq_getElem i.isLt] at h
    exact Option.some.inj h
  refine ⟨A.m ∘ ix,(fun i=>by rw [Function.comp_apply,A.rank_child,←hr]),
    (fun i=>A.origin (ix i)),?_⟩
  intro w i
  have he := A.returned w (ix i)
  have hEntry : ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w =
      ⟨k+1,b,W.run w⟩ := hW w
  have hk' : rank j-1=k := by omega
  dsimp only
  rw [hEntry,hk']
  simpa only [hRow i,Function.comp_apply] using he

end
end ColdStartV13.VisitGaussianV0704Step58FixedCoefficientArray
#print axioms ColdStartV13.VisitGaussianV0704Step58FixedCoefficientArray.padded_l1
#print axioms ColdStartV13.VisitGaussianV0704Step58FixedCoefficientArray.reference
