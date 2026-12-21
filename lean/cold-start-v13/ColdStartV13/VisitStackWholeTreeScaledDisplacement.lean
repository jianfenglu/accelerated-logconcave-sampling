import ColdStartV13.VisitStackWholeTreeScaledRestrict
import ColdStartV13.VisitStackMixedScale

namespace ColdStartV13.VisitStackWholeTreeScaledDisplacement
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaledObservedRead
open ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackDisplacement
open ColdStartV13.VisitNativeChronologicalBridge ColdStartV13.VisitPhysicalDiagonalMark
open ColdStartV13.VisitStackWholeTreeScaledRestrict
open scoped NNReal
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "A" => Array X n
local notation "S" => State d m

/-- Exact weighted-input, unscaled-output tested displacement of a
true physical row: the minimum-radius inverse cancels before taking
a norm. The full-tree row is checked pointwise against its chronology. -/
theorem row_lip (r : Slots m n) (hr : r.rows.Nodup) (R : Radii n) (P : Program X n)
    (e : X×A≃X×A) (he : ∀u,(e u).1=u.1) (hE : ∀u,(e u).2=observedArray P u)
    (C : S≃S) (i : Idx n) (hRow : ∀y,readBlock (label r i) (C y).2=
      readBlock (label r i) (fullFor r hr e y).2)
    (s : Fin m→ℝ) (hs : ∀k,s k≠0) (hMatch : ∀i,s (label r i)=relativeRadius R i)
    {B : NNReal} (hB : LipschitzWith B (mixedDisp R P)) :
    LipschitzWith B (fun v : S=>
      let q := (v.1,(scale s hs).symm v.2)
      readBlock (label r i) ((C q).2-q.2)) := by
  let Q : S→L[ℝ]Tape X n := (packCLM n).comp (selectPair r)
  let G : Tape X n→L[ℝ]X :=
    (VisitStackArrayRows.read i).comp ((ContinuousLinearMap.snd ℝ X A).comp (splitCLM n))
  have hQ : ‖Q‖≤1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (packCLM_norm_le n) (select_norm r) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hRead : ‖(VisitStackArrayRows.read i : A→L[ℝ]X)‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact read_le i v
  have hG : ‖G‖≤1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hRead ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ X A) (splitCLM_norm_le n)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hEq : (fun v : S=>let q := (v.1,(scale s hs).symm v.2)
      readBlock (label r i) ((C q).2-q.2))=G ∘ mixedDisp R P ∘ Q := by
    funext v
    let q : S := (v.1,(scale s hs).symm v.2)
    let a := selectArray r q.2
    have hS := scale_pull r R s hs hMatch q.1 q.2
    have hSq : selectPair r v=scalePair R (q.1,a) := by
      rw [select_pair r q.1 q.2] at hS
      change selectPair r (v.1,scale s hs ((scale s hs).symm v.2))=scalePair R (q.1,a) at hS
      rwa [ContinuousLinearEquiv.apply_symm_apply] at hS
    have hp : Q v=scaleTape R (pack q.1 a) := by
      change packCLM n (selectPair r v)=_
      rw [hSq,packCLM_apply]
      change pack q.1 (forward R a)=scaleTape R (pack q.1 a)
      exact pack_forward R q.1 a
    have hD : (fullFor r hr e q).2=q.2+fillArray r (observedArray P (q.1,a)-a) := by
      change (fullFor r hr e (q.1,q.2)).2=q.2+fillArray r (observedArray P (q.1,a)-a)
      rw [full_array r hr e he q.1 q.2,hE]
    have hDiff : G (VisitStackDisplacement.displacement (VisitStackScaledPath.chart P) (pack q.1 a))=
        VisitStackArrayRows.read i (observedArray P (q.1,a)-a) := by
      change VisitStackArrayRows.read i ((splitCLM n (VisitStackDisplacement.displacement
        (VisitStackScaledPath.chart P) (pack q.1 a))).2)=_
      unfold VisitStackDisplacement.displacement
      rw [map_sub]
      change VisitStackArrayRows.read i ((splitCLM n (VisitStackScaledPath.chart P (pack q.1 a))).2-
        (splitCLM n (pack q.1 a)).2)=
          VisitStackArrayRows.read i (unpack (VisitStackScaledPath.chart P (pack q.1 a))-a)
      rw [split_second,split_second,unpack_pack]
    change readBlock (label r i) ((C q).2-q.2)=G (mixedDisp R P (Q v))
    rw [hp,mixed_exact,hDiff]
    rw [map_sub,hRow q,hD,map_add,fill_capture r hr]
    abel
  rw [hEq]
  have hQl : LipschitzWith 1 Q := Q.lipschitzWith.weaken (NNReal.coe_le_coe.mp hQ)
  have hGl : LipschitzWith 1 G := G.lipschitzWith.weaken (NNReal.coe_le_coe.mp hG)
  simpa only [mul_one,one_mul] using hGl.comp (hB.comp hQl)

end
end ColdStartV13.VisitStackWholeTreeScaledDisplacement
#print axioms ColdStartV13.VisitStackWholeTreeScaledDisplacement.row_lip
