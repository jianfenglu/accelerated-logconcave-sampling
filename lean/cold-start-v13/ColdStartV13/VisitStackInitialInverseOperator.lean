import ColdStartV13.VisitStackNativeInitialJoint
import ColdStartV13.VisitStackActualRootJacobian

namespace ColdStartV13.VisitStackInitialInverseOperator
open Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitStackInitialRawBank ColdStartV13.VisitStackNativeInitialJoint
open ColdStartV13.VisitInitialSupportedPhysicalMarks ColdStartV13.VisitInitialMarkedClock
open ColdStartV13.VisitInitialPhysicalMarks ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.VisitScoreBlockCoordinates ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.ClockFittedAllSlots
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "W" => V (Bool×Fin d)
local notation "Op" => W→L[ℝ]W

/-- The padded initial chart itself, with its native price and
continuous inverse linear map, modeled before taking adjoints. -/
def jointEquiv (D : W→Op) (hD : ContDiff ℝ 2 D) (hsmall : ∀ y,‖D y‖≤1/2)
    (y : W) : W≃L[ℝ]W := by
  have h := inverse_facts D hD hsmall
  exact ContinuousLinearEquiv.equivOfInverse (VisitInverseScoreBanks.A D y) (VisitInverseScoreBanks.J D y)
    (fun v=>DFunLike.congr_fun (h.2.2.2.1 y) v)
    (fun v=>DFunLike.congr_fun (h.2.2.1 y) v)

theorem jointEquiv_apply (D : W→Op) (hD : ContDiff ℝ 2 D) (hsmall : ∀ y,‖D y‖≤1/2)
    (y v : W) : jointEquiv D hD hsmall y v=(ContinuousLinearMap.id ℝ W+D y) v := rfl

theorem score_joint_eq (D : W→Op) (hD : ContDiff ℝ 2 D) (hsmall : ∀ y,‖D y‖≤1/2)
    (y v : W) :
    score D 1 y v=(jointEquiv D hD hsmall y).symm.toContinuousLinearMap.adjoint v-v := by
  change ((1:ℝ)⁻¹ • ((VisitInverseScoreBanks.J D y-ContinuousLinearMap.id ℝ W).adjoint)) v=_
  rw [inv_one,one_smul,map_sub,sub_apply,adjoint_id,id_apply]
  rfl

theorem score_reg (D : W→Op) (hD : ContDiff ℝ 2 D) (hsmall : ∀ y,‖D y‖≤1/2) :
    ContDiff ℝ 2 (score D 1) := by
  have hJ := (inverse_facts D hD hsmall).2.1
  have hd := hJ.sub (contDiff_const (c:=ContinuousLinearMap.id ℝ W))
  have hh := (adjoint.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp hd
  have e : score D 1=(fun x=>(VisitInverseScoreBanks.J D x-ContinuousLinearMap.id ℝ W).adjoint) := by
    funext y
    simp only [score,VisitInverseScoreBanks.E₀,inv_one,one_smul]
  rw [e]
  exact hh

theorem scheduled_initial_small {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s)
    (hCut : B^2≤K) {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let P := paddedCorrection F t
    ContDiff ℝ 1 P ∧ ContDiff ℝ 2 (fderiv ℝ P) ∧ ∀ y,‖fderiv ℝ P y‖≤1/2 := by
  intro F P
  have ha : 0<Precision.a B K := Precision.a_pos (by omega)
  have hq := (scheduled_row_inputs hB hK hdy hCut).2.1
  have hq2 := (scheduled_row_inputs hB hK hdy hCut).2.2.1
  have hs := (actual_initial_supported_jets hB hK hdy hCut hk hU hsc hLip x₀ hmode ht
    (0:W) true (n:=1) (by decide) (by decide)).1 false
  have hp : ContDiff ℝ ω P := (includeBlock (ι:=Fin d) true).contDiff.comp hs
  have hD : ContDiff ℝ 2 (fderiv ℝ P) := hp.fderiv_right (by simp)
  refine ⟨hp.of_le (by simp),hD,?_⟩
  intro y
  have hRaw := actual_supported_raw_banks hB hK hdy hCut hk hU hsc hLip x₀ hmode ht y
  have hBnk := native_raw_to_banks _ y hD _ (hRaw 0 (by decide)) (hRaw 1 (by decide)) (hRaw 2 (by decide))
  have hm : 0≤priceC (Precision.q B K)*Precision.a B K := by unfold priceC; positivity
  have h₀ := b0_op_of_splits _ y hm hBnk.1.1
  have hc := priceC_small hq hq2 hB (r:=1) (by norm_num) (by norm_num)
  exact h₀.trans (by simpa only [Precision.a,mul_one] using hc)

#print axioms jointEquiv_apply
#print axioms score_joint_eq
#print axioms score_reg
#print axioms scheduled_initial_small
end
end ColdStartV13.VisitStackInitialInverseOperator
