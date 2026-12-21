import ColdStartV13.VisitInitialArrayUniformInverse
import ColdStartV13.VisitUniformFamilyLift
import ColdStartV13.VisitMovingRelativeNativeScore
import ColdStartV13.VisitStackInverseSecond
namespace ColdStartV13.VisitMovingChartControls
open Set
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitStackThirdCalculus ColdStartV13.VisitFreshThirdCalculus
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitFamilyPoly ColdStartV13.VisitStackInverseSecond
open scoped NNReal
noncomputable section
set_option maxHeartbeats 650000
variable {I E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def UniformCap (a : I→E→F) : Prop := ∃ B : NNReal, ∀ i x, ‖a i x‖ ≤ B
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem uniformOfReal {a : I→E→F} (B : ℝ) (h : ∀ i x,‖a i x‖≤B) : UniformCap a :=
  ⟨B.toNNReal,fun i x=>(h i x).trans (Real.le_coe_toNNReal _)⟩
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem UniformCap.family {a : I→E→F} (h : UniformCap a) : Family a := by
  obtain ⟨B,h⟩ := h; exact Family.bounded B B.coe_nonneg h
structure Controls (C : I→E≃E) (v : I→E→E) : Prop where
  sm : ∀i,ContDiff ℝ 3 (C i)
  invsm : ∀i,ContDiff ℝ 3 (C i).symm
  bilip : ∃ L : NNReal,∀i,LipschitzWith L (C i) ∧ LipschitzWith L (C i).symm
  second : UniformCap (fun i=>fderiv ℝ (fderiv ℝ (C i)))
  third : ∃ K : NNReal,∀i x,‖iteratedFDeriv ℝ 3 (C i) x‖≤K
  velSm : ∀i,ContDiff ℝ 2 (v i)
  velD : UniformCap (fun i=>fderiv ℝ (v i))
  velDD : UniformCap (fun i=>fderiv ℝ (fderiv ℝ (v i)))
  origin : ∃ K : NNReal,∀i,‖C i 0‖≤K ∧ ‖v i 0‖≤K
namespace Controls
variable {C : I→E≃E} {v : I→E→E}
theorem dI (h : Controls C v) : UniformCap (fun i=>fderiv ℝ (C i).symm) := by
  obtain ⟨L,hL⟩ := h.bilip
  exact ⟨L,fun i x=>((h.invsm i).differentiable (by norm_num) x).hasFDerivAt.le_of_lipschitz (hL i).2⟩
theorem ddI (h : Controls C v) : UniformCap (fun i=>fderiv ℝ (fderiv ℝ (C i).symm)) := by
  obtain ⟨L,hL⟩ := h.bilip; obtain ⟨M,hM⟩ := h.second
  refine ⟨L^3*M,fun i x=>?_⟩
  apply (inverse_second_norm (C i) ((h.sm i).of_le (by norm_num)) ((h.invsm i).of_le (by norm_num)) (hL i).2 x).trans
  push_cast; exact mul_le_mul_of_nonneg_left (hM i _) (by positivity)
theorem price (h : Controls C v) (i : I) : PricedThird (C i) ∧ Priced (C i).symm := by
  obtain ⟨L,hL⟩ := h.bilip; obtain ⟨M,hM⟩ := h.second; obtain ⟨N,hN⟩ := h.third; obtain ⟨J,hJ⟩ := h.ddI
  exact ⟨⟨h.sm i,Priced.of_bound ((h.sm i).of_le (by norm_num)) (hL i).1 (hM i),N,hN i⟩,
    Priced.of_bound ((h.invsm i).of_le (by norm_num)) (hL i).2 (hJ i)⟩
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem forward_growth {a : I→E→F} {L K : NNReal} (hL : ∀ i,LipschitzWith L (a i)) (hK : ∀i,‖a i 0‖≤K) :
    Family a := by
  apply Family.of_pow ((K:ℝ)+L) (by positivity) 1
  intro i x
  have hd : ‖a i x-a i 0‖≤(L:ℝ)*‖x‖ := by simpa only [sub_zero] using (hL i).norm_sub_le x 0
  have hs := norm_add_le (a i x-a i 0) (a i 0)
  rw [sub_add_cancel] at hs
  refine hs.trans ((add_le_add hd (hK i)).trans ?_)
  rw [pow_one]
  nlinarith [mul_nonneg K.coe_nonneg (norm_nonneg x),L.coe_nonneg]
theorem growth (h : Controls C v) : Family (fun i=>⇑(C i)) ∧ Family v ∧ Family (fun i=>⇑(C i).symm) := by
  obtain ⟨K,hK⟩ := h.origin; obtain ⟨L,hL⟩ := h.bilip; obtain ⟨A,hA⟩ := h.velD
  refine ⟨forward_growth (fun i=>(hL i).1) (fun i=>(hK i).1),forward_growth (L:=A) (fun i=>?_) (fun i=>(hK i).2),
    forward_growth (fun i=>(hL i).2) (K:=L*K) (fun i=>?_)⟩
  · exact lipschitzWith_of_nnnorm_fderiv_le ((h.velSm i).differentiable (by norm_num)) (fun x=>NNReal.coe_le_coe.mp (hA i x))
  · have hh := (hL i).2.norm_sub_le 0 (C i 0)
    rw [Equiv.symm_apply_apply,sub_zero,zero_sub,norm_neg] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hK i).1 L.coe_nonneg)
end Controls
end
end ColdStartV13.VisitMovingChartControls
#print axioms ColdStartV13.VisitMovingChartControls.Controls.growth
