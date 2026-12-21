import ColdStartV13.VisitImpulseLocalClockCoefficients
import ColdStartV13.VisitImpulseLocalResidualRegularity

/-! Joint time–tape regularity of the three genuine terminal rows
and their required frozen-pair derivative. The space is the actual
W×G max-norm product, with the entering center constant for that derivative. -/
namespace ColdStartV13.VisitImpulseLocalClockJointRows
open Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid
open ColdStartV13.VisitImpulseLocalClockCoefficients ColdStartV13.VisitImpulseLocalLeadingClock
open ColdStartV13.VisitImpulseLocalResidualRegularity ColdStartV13.ComparisonTableTree
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.GainSkewScalar ColdStartV13.VisitShift
open ColdStartV13.VisitCoefficients ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonImpulseGrowth ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitContinuousReadoutGrowth
open ColdStartV13.ComparisonMomentStep ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitLocalOutputTableEnergy
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "Y"=>E×Z
local notation "T"=>ℝ×Y

set_option maxHeartbeats 350000 in
/-- Evaluate or differentiate the same selected nodal force table; only
the already fixed finite weights vary in time. -/
theorem read (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (P:Z→L[ℝ]E) (b:Cube C.p→ℝ→ℝ) (hb:∀j,Continuous (b j)) :
    let H:=fun t (y:Y)=>P y.2+∑j,b j t • row C hr hr1 y.1 j y.2
    Continuous (fun z:T=>H z.1 z.2) ∧
      Continuous (fun z:T=>fderiv ℝ (fun w:Z=>H z.1 (z.2.1,w)) z.2.2) :=by
  intro H
  let R:=fun j (y:Y)=>row C hr hr1 y.1 j y.2
  have hR(j:Cube C.p):ContDiff ℝ 2 (R j):=
    actualForce_contDiff C.frame hr hr1 (fun _ hv _=>force_two C hv) (by norm_num) j
  let J:=ContinuousLinearMap.inr ℝ E Z
  have hF(t:ℝ) (y:Y):
      fderiv ℝ (fun w:Z=>H t (y.1,w)) y.2=
        P+∑j,b j t • (fderiv ℝ (R j) y).comp J :=by
    have hJ:HasFDerivAt (fun w:Z=>(y.1,w)) J y.2:=by
      simpa only [J,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero]
        using ((J.hasFDerivAt (x:=y.2)).const_add (y.1,0))
    have hOne (j:Cube C.p):HasFDerivAt (fun q:Z=>b j t • R j (y.1,q))
        (b j t • (fderiv ℝ (R j) y).comp J) y.2:=
      (((hR j).differentiable (by norm_num) y).hasFDerivAt.comp y.2 hJ).const_smul (b j t)
    have hSum:HasFDerivAt (fun q:Z=>∑j,b j t • R j (y.1,q))
        (∑j,b j t • (fderiv ℝ (R j) y).comp J) y.2:=
      HasFDerivAt.fun_sum (fun j _=>hOne j)
    exact ((P.hasFDerivAt (x:=y.2)).add hSum).fderiv
  constructor
  · exact (P.continuous.comp continuous_snd.snd).add (continuous_finsetSum _
      (fun j _=>((hb j).comp continuous_fst).smul ((hR j).continuous.comp continuous_snd)))
  · simp_rw [hF]
    exact continuous_const.add (continuous_finsetSum _ (fun j _=>
      ((hb j).comp continuous_fst).smul
        ((((hR j).fderiv_right (m:=1) (by norm_num)).continuous.comp continuous_snd).clm_comp
          continuous_const)))

theorem position_eq (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (t:ℝ) (x:E) (w:Z):
    clockRow C hr hr1 x false t w=w.1+
      ∑j,thetaW C.p r (1/2) (C.q^2) C.L t 1 (1/2) j • row C hr hr1 x j w:=
  VisitCoefficientAllClockRows.native_eq C.frame hr hr1 x t false false true w

theorem position_rate_eq (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (t:ℝ) (x:E) (w:Z):
    dotRow C hr hr1 x false t w=
      ∑j,VisitLocalPositionClockEnergy.wClockRate true C.p C.q C.L r t j • row C hr hr1 x j w:=by
  simpa only [VisitCoefficientAllClockRows.native,VisitCoefficientAllClockRows.datum,
    VisitCoefficientAllClockRows.coeff,clockRow,dotRow,ite_true,Bool.false_eq_true,ite_false,zero_add,row]
    using VisitCoefficientAllClockRows.native_eq C.frame hr hr1 x t true false true w

set_option maxHeartbeats 350000 in
theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) :
    Continuous (fun q:T=>clockRow C hr hr1 q.2.1 false q.1 q.2.2) ∧
    Continuous (fun q:T=>dotRow C hr hr1 q.2.1 false q.1 q.2.2) ∧
    Continuous (fun q:T=>dotRow C hr hr1 q.2.1 true q.1 q.2.2) ∧
    Continuous (fun q:T=>fderiv ℝ (clockRow C hr hr1 q.2.1 false q.1) q.2.2) ∧
    Continuous (fun q:T=>fderiv ℝ (dotRow C hr hr1 q.2.1 true q.1) q.2.2) :=by
  have hi:=read C hr hr1 (ContinuousLinearMap.fst ℝ E E)
    (fun j t=>thetaW C.p r (1/2) (C.q^2) C.L t 1 (1/2) j) (position_value _ _ _ _)
  have hv:=read C hr hr1 (0:Z→L[ℝ]E)
    (fun j t=>VisitLocalPositionClockEnergy.wClockRate true C.p C.q C.L r t j) (position_rate _ _ _ _)
  have hg:=read C hr hr1 (0:Z→L[ℝ]E) (fun j t=>wgt C true t j) (wgt_cont C)
  have he (t:ℝ) (x:E):(clockRow C hr hr1 x false t)=fun w:Z=>
    w.1+∑j,thetaW C.p r (1/2) (C.q^2) C.L t 1 (1/2) j • row C hr hr1 x j w:=
    funext (position_eq C hr hr1 t x)
  have hge (t:ℝ) (x:E):(dotRow C hr hr1 x true t)=fun w:Z=>
    ∑j,wgt C true t j • row C hr hr1 x j w:=funext (dot_spare C hr hr1 x t)
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp_rw [position_eq C hr hr1]
    exact hi.1
  · simp_rw [position_rate_eq C hr hr1]
    simpa only [zero_apply,zero_add] using hv.1
  · simp_rw [dot_spare C hr hr1]
    simpa only [zero_apply,zero_add] using hg.1
  · simp_rw [he]
    exact hi.2
  · simp_rw [hge]
    simpa only [zero_apply,zero_add] using hg.2

end
end ColdStartV13.VisitImpulseLocalClockJointRows
#print axioms ColdStartV13.VisitImpulseLocalClockJointRows.read
#print axioms ColdStartV13.VisitImpulseLocalClockJointRows.actual
