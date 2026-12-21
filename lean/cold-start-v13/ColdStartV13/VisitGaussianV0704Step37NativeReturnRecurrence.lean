import ColdStartV13.VisitGaussianV0704NativeResidual
import ColdStartV13.VisitGaussianV0704Step13NativeError

open private ColdStartV13.VisitGaussianV0704Step13NativeError.accumulate_sum
  ColdStartV13.VisitGaussianV0704Step13NativeError.toLp_list_sum
  from ColdStartV13.VisitGaussianV0704Step13NativeError
namespace ColdStartV13.VisitGaussianV0704Step37NativeReturnRecurrence
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step13NativeError
open ColdStartV13.VisitGaussianV0704Step16PairedTree ColdStartV13.VisitGaussianV0704Step17FixedTrace
open ColdStartV13.VisitGaussianV0704Step36IndexedClockPrice
open Finset WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

/-- Actual executed and comparison return difference at a literal
paired entry. No clock correction is added here: the correction is
already part of the exact native auxiliary comparison execution. -/
def difference (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d) (v : Entry C) : E :=
  (toLp 2 (VisitController.visit C.q C.L g n v.1 v.2.2.exec).value : E)-
    (VisitGaussianOffTreeCompareVisit.visit C B n v.1 v.2.2.cmp).ret

private theorem exec_physical (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d)
    (k : ℕ) (s : Config C.p d) (h : s.task=.physical) :
    (toLp 2 (VisitController.visit C.q C.L g n (k+1) s).value : E)=
      ∑ i,outputWeight C.p i • toLp 2 (VisitController.visit C.q C.L g n k
        (execOut C g n k s i)).value := by
  have hn : s.task≠.decode := by rw [h];decide
  have ha : s.task≠.auxiliary := by rw [h];decide
  rw [VisitController.visit,ite_eq_right hn]
  simp only [ite_eq_right ha]
  rw [ColdStartV13.VisitGaussianV0704Step13NativeError.accumulate_sum,
    ColdStartV13.VisitGaussianV0704Step13NativeError.toLp_list_sum,Fin.sum_univ_def]
  simp only [Function.comp_def,execOut,execShift,execRef,
    List.finRange,List.map_ofFn,WithLp.toLp_smul]

private theorem comparison_physical (C : Data d) (B : ClockBank d) (n : Noise C.p d)
    (k : ℕ) (s : State C.p d) (h : s.cfg.task=.physical)
    (hv : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed) :
    (VisitGaussianOffTreeCompareVisit.visit C B n (k+1) s).ret =
      ∑ i,outputWeight C.p i • (VisitGaussianOffTreeCompareVisit.visit C B n k (cmpOut C B n k s hv i)).ret := by
  have hn : s.cfg.task≠.decode := by rw [h];decide
  have ha : s.cfg.task≠.auxiliary := by rw [h];decide
  simp only [VisitGaussianOffTreeCompareVisit.visit,dite_eq_left hv,ite_eq_right hn,ite_eq_right ha]
  rfl

/-- Literal signed return recurrence of the original coupled
traversals. Positive, normalized weights apply only to outputs.
A physical call has zero extra term; an off-tree auxiliary call
has precisely its actual fitted-G versus true same-tape spare. -/
theorem internal (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    {b k : ℕ} (s : Paired C b (k+1)) (h : s.exec.task≠.decode) :
    difference C B g n ⟨k+1,b,s⟩=
      (∑ i,outputWeight C.p i •
        difference C B g n ⟨k,b+1,VisitGaussianV0704Step16PairedTree.output C B g n s i⟩)+
        residual C B n ⟨k+1,b,s⟩ := by
  have ht : s.exec.task=s.cmp.cfg.task := congrArg Layout.task s.hLayout
  let hV:=valid C s.hCmp
  by_cases aux : s.exec.task=.auxiliary
  · have hA : s.cmp.cfg.task=.auxiliary := ht.symm.trans aux
    have he := auxiliary C B g n k s.exec s.cmp s.hLayout aux hV
    simp only [difference,VisitGaussianV0704Step36IndexedClockPrice.residual,ite_eq_left hA,
      VisitGaussianV0704Step16PairedTree.output]
    exact he
  · have hP : s.exec.task=.physical := by cases he : s.exec.task <;> simp_all
    have hC : s.cmp.cfg.task=.physical := ht.symm.trans hP
    have hCA : s.cmp.cfg.task≠.auxiliary := by rw [hC];decide
    unfold difference
    simp only [VisitGaussianV0704Step36IndexedClockPrice.residual,ite_eq_right hCA,add_zero]
    rw [exec_physical C g n k s.exec hP,comparison_physical C B n k s.cmp hC hV,
      ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (smul_sub _ _ _).symm

/-- Literal terminal difference, including any auxiliary terminal
reference. The numerical force in the comparison is the posterior
at that saved true entering center. -/
theorem terminal (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    {b : ℕ} (s : Paired C b 0) (h : s.exec.task≠.decode) :
    difference C B g n ⟨0,b,s⟩=
      (toLp 2 (g s.exec.row.center) : E)-C.frame.force s.cmp.cfg.row.radius (center s.cmp) := by
  have ht : s.exec.task=s.cmp.cfg.task := congrArg Layout.task s.hLayout
  have hc : s.cmp.cfg.task≠.decode := ht ▸ h
  simp only [difference,VisitController.visit,VisitGaussianOffTreeCompareVisit.visit,h,hc,ite_false]

end
end ColdStartV13.VisitGaussianV0704Step37NativeReturnRecurrence
#print axioms ColdStartV13.VisitGaussianV0704Step37NativeReturnRecurrence.internal
#print axioms ColdStartV13.VisitGaussianV0704Step37NativeReturnRecurrence.terminal
