import ColdStartV13.VisitInitialCompactOperators
import ColdStartV13.VisitInitialPhysicalPrefix
import Mathlib.Analysis.Normed.Ring.Units

namespace ColdStartV13.VisitInitialCanonicalTail
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitInitialPhysicalPrefix
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialSignedBound
open scoped BigOperators RealInnerProductSpace ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => (X→L[ℝ]X)

theorem rootK_eq (S D J : Op) (hR : (1+S)*J=1) (hL : J*(1+S)=1) :
    canonicalRootK S D=J*D := by
  let u : Opˣ := ⟨1+S,J,hR,hL⟩
  unfold canonicalRootK
  exact congrArg (fun B : Op=>B*D) (Ring.inverse_unit u)

theorem rootK_bound (S D : Op) (hS : ‖S‖≤(1/256:ℝ)) (hD : ‖D‖≤1) :
    ‖canonicalRootK S D‖≤2 := by
  have hs : ‖-S‖<1 := by rw [norm_neg]; linarith
  have hJ : ‖Ring.inverse (1+S)‖≤2 := by
    rw [show 1+S=(1:Op)-(-S) by abel,NormedRing.inverse_one_sub (-S) hs]
    change ‖∑'k : ℕ,(-S)^k‖≤2
    have h := tsum_geometric_le_of_norm_lt_one (-S) hs
    rw [norm_neg] at h
    have h1 : ‖(1:Op)‖≤1 := ContinuousLinearMap.norm_id_le
    have h2 : (1-‖S‖)⁻¹≤2 := by
      apply inv_le_of_inv_le₀ (by norm_num : (0:ℝ)<2)
      linarith
    exact h.trans (by linarith [h1,h2])
  exact (norm_mul_le _ _).trans (by simpa using mul_le_mul hJ hD (norm_nonneg _) (by norm_num : (0:ℝ)≤2))

/-- Takes the real, finite expectation of the true absolute risk
from its already verified ENNReal estimate, without requiring
measurability or moment hypotheses beyond those in the estimate. -/
theorem real_risk {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E→ℝ)
    (C : ℝ) (hC : 0≤C) (h : (∫⁻ y,ENNReal.ofReal |f y| ∂μ)≤ENNReal.ofReal C) :
    |∫ y,f y ∂μ|≤C := by
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hC] at hh
  rw [←Real.norm_eq_abs]
  exact (norm_integral_le_lintegral_norm f).trans (by simpa only [Real.norm_eq_abs] using hh)

/-- Glue at the signed-scalar level. The real error budget is on the
true difference of contractions for each closed time; no signed
extension or endpoint mass is replaced. The numeric manuscript
bound plugs in C=ε₀⁴. -/
theorem signed_tail {m : ℕ} (hm : 1≤m) (full pre : ℝ→ℝ)
    (hF : ContinuousOn full (Icc (0:ℝ) (1/2)))
    (hP : ContinuousOn pre (Icc (0:ℝ) (1/2)))
    (hc : signedFejer m pre=0) (C : ℝ) (hC : 0≤C)
    (hA : ∀ t∈Icc (0:ℝ) (1/2),|full t-pre t|≤C) :
    |signedFejer m full|≤C := by
  have h := uniform hm (fun t=>full t-pre t) C hC hA
  rwa [signed_sub m full pre (hF.intervalIntegrable_of_Icc (by norm_num))
    (hP.intervalIntegrable_of_Icc (by norm_num)),hc,sub_zero] at h

#print axioms rootK_eq
#print axioms rootK_bound
#print axioms real_risk
#print axioms signed_tail
end
end ColdStartV13.VisitInitialCanonicalTail
