import ColdStartV13.VisitStackScheduledRoutedBudget
import ColdStartV13.VisitStackMixedScale

namespace ColdStartV13.VisitStackScheduleNativeProbe
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackScheduledRoutedBudget
open ColdStartV13.ComparisonTableBounds
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rowPrice (A K : ℕ) (hK : 16≤K) : NNReal :=
  ⟨3*14680064*(Precision.q A K)⁻¹^9*Precision.a A K,by
    have hq : 0<Precision.q A K := Precision.q_pos (by omega)
    have ha : 0<Precision.a A K := Precision.a_pos (by omega)
    positivity⟩

/-- At the actual maximum schedule depth, both the pure inverse
feedback and the joint mixed displacement obey one quarter, using
the original deterministic row price rather than a new premise. -/
theorem schedule_probe {A K s n : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s)
    (hCut : A^2≤K) (hn : n≤K) (R : Radii n) (P : Program E n)
    (hw : weightsOk (scaled R P)) (hs : smallBlocks (rowPrice A K hK) (scaled R P))
    (hm : mixedBlocks (rowPrice A K hK) R P) :
    (rowPrice A K hK:ℝ)*(2+2*(n:ℝ))≤1/4 ∧
      LipschitzWith (1/4:NNReal) (mixedDisp R P) := by
  let B := rowPrice A K hK
  have hb := actual_budget hA hK hdy hCut hn
  have hc : (B:ℝ)*(2*(2+2*(K:ℝ)))≤1/4 := hb.2.1
  have hr : (B:ℝ)≤1/4 :=
    (le_mul_of_one_le_right B.coe_nonneg (by linarith [show 0≤(K:ℝ) by positivity] : 1≤2*(2+2*(K:ℝ)))).trans hc
  refine ⟨hb.1,uniform_mixed R P hn hw hs hm (NNReal.coe_le_coe.mp (by norm_num : ((1/4:NNReal):ℝ)≤1)) ?_ ?_⟩
  · exact_mod_cast hr
  · exact_mod_cast hc

#print axioms schedule_probe
end
end ColdStartV13.VisitStackScheduleNativeProbe
