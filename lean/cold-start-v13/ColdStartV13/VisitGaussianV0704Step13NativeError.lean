import ColdStartV13.VisitGaussianNativeExecStep
import ColdStartV13.VisitGaussianOffTreeReturnRMS
import ColdStartV13.VisitGaussianOffTreeCreatorError

namespace ColdStartV13.VisitGaussianV0704Step13NativeError
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareNode
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianOffTreeEndG
open WithLp Finset
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

private theorem fold_accumulate (xs : List (ℝ×VisitController.Result d)) (z : Vec d) :
    xs.foldl (fun out a=>out+a.1 • a.2.value) z =
      z+(xs.map (fun a=>a.1 • a.2.value)).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons a as ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]

private theorem accumulate_sum (xs : List (ℝ×VisitController.Result d)) :
    accumulate xs=(xs.map (fun a=>a.1 • a.2.value)).sum := by
  simpa only [accumulate,zero_add] using fold_accumulate xs 0

private theorem toLp_list_sum (xs : List (Vec d)) :
    (toLp 2 xs.sum : E)=(xs.map (toLp 2 : Vec d→E)).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.sum_cons,WithLp.toLp_add,ih,List.map_cons]

theorem exec_aux (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d)
    (k : ℕ) (e : Config C.p d) (he : e.task=.auxiliary) :
    (toLp 2 (VisitController.visit C.q C.L g n (k+1) e).value : E) =
      (∑ i,outputWeight C.p i • toLp 2 (VisitController.visit C.q C.L g n k
        (execOut C g n k e i)).value)-e.row.speed⁻¹ • toLp 2 (readGain n e) := by
  have hn : e.task≠.decode := by rw [he];decide
  rw [VisitController.visit,ite_eq_right hn]
  simp only [ite_eq_left he,WithLp.toLp_sub,WithLp.toLp_smul]
  apply congrArg (fun v : E=>v-e.row.speed⁻¹ • toLp 2 (readGain n e))
  rw [accumulate_sum,toLp_list_sum,Fin.sum_univ_def]
  simp only [Function.comp_def,execOut,execShift,execRef,
    List.finRange,List.map_ofFn,WithLp.toLp_smul]

/-- Native Eq. (return) error on one actual same-tape off-tree
visit. The only non-output error is the priced exact-vs-fitted final
G of the same comparison clock, at the original δ. -/
theorem auxiliary (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (k : ℕ) (e : Config C.p d) (s : State C.p d) (hl : layout e=layout s.cfg)
    (he : e.task=.auxiliary)
    (h : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed) :
    let v := step C B n k s
    let z := (v.W,v.G)
    (toLp 2 (VisitController.visit C.q C.L g n (k+1) e).value : E)-(visit C B n (k+1) s).ret =
      (∑ i,outputWeight C.p i •
        ((toLp 2 (VisitController.visit C.q C.L g n k (execOut C g n k e i)).value : E)-
          (visit C B n k (cmpOut C B n k s h i)).ret))+
      s.cfg.row.speed⁻¹ • ((B s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed (center s) 1 z).2 -
        fitG C h (center s) z) := by
  intro v z
  have ht : s.cfg.task=.auxiliary := (congrArg Layout.task hl).symm.trans he
  have hD : s.cfg.task≠.decode := by rw [ht];decide
  have hδ : e.row.speed=s.cfg.row.speed := congrArg (Label.δ ∘ Layout.row) hl
  have hG : (toLp 2 (readGain n e) : E)=v.G := by
    have hp : e.path=s.cfg.path := congrArg Layout.path hl
    simp only [v,step,readGain,he,ht,reduceCtorEq,ite_false,hp]
  have hC : (visit C B n (k+1) s).ret =
      run C h (B s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed) (center s) z
        (fun i=>(visit C B n k (cmpOut C B n k s h i)).ret) := by
    simp only [VisitGaussianOffTreeCompareVisit.visit,dite_eq_left h,ite_eq_right hD,ite_eq_left ht]
    rfl
  rw [exec_aux C g n k e he,hC,hδ,hG]
  simp only [run,z,smul_sub,Finset.sum_sub_distrib]
  abel

end
end ColdStartV13.VisitGaussianV0704Step13NativeError
#print axioms ColdStartV13.VisitGaussianV0704Step13NativeError.auxiliary
