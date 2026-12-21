import ColdStartV13.VisitImpulseLocalCompactRows
import ColdStartV13.VisitImpulseLocalCompactDerivative

namespace ColdStartV13.VisitImpulseLocalCompactTrajectory
open Set MeasureTheory ContinuousLinearMap Finset
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid ColdStartV13.LocalZeroGainBlock
open ColdStartV13.VisitImpulsePhi0Frozen ColdStartV13.VisitImpulseLocalClockWeights
open ColdStartV13.VisitImpulseNativeClockEnvelope
open ColdStartV13.VisitImpulseLocalCompactDerivative
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {p : ℕ} {q L r : ℝ}
local notation "B" => X×X
local notation "I" => Bool×Cube p

/-- Quantitative envelopes for the unchanged Φ⁰ output, velocity and
spatial Jacobian derivative. The input pair is reused in all three. -/
theorem actual (F : Frame p q L X) (hr : 0<r) (hr₁ : r≤1)
    (hF : ∀ t : ℝ,0<t→t≤1→ContDiff ℝ 1 (F.force t)) :
    ∃ M≥(0:ℝ),∀ t∈Icc (0:ℝ) 1,∀ z : X×B,
      ‖phi0 F hr hr₁ t z‖≤M*(1+‖z‖) ∧
      ‖velocity F hr hr₁ t z‖≤M*(1+‖z‖) ∧ ‖jacRate F hr hr₁ t z‖≤M := by
  obtain ⟨D,hD,hDw⟩ := VisitImpulseLocalCompactRows.coefficient p q L r
  obtain ⟨M,hM,hB⟩ := VisitImpulseLocalCompactRows.bank F hr hr₁ hF
  let M₀ := 1+D*M
  have hDM : D*M≤M₀ := le_add_of_nonneg_left (by norm_num)
  refine ⟨M₀,(mul_nonneg hD hM).trans hDM,?_⟩
  intro t ht z
  let A := fun i : I=> injections F hr hr₁ i z.1 z.2
  let J := fun i : I=> fderiv ℝ (injections F hr hr₁ i z.1) z.2
  have hG (i : I) : ‖A i‖≤M*(1+‖z‖) := (hB i z).1
  have hN (i : I) : ‖J i‖≤M := (hB i z).2
  obtain ⟨hW,hR⟩ := hDw t ht
  have hz : 0≤1+‖z‖ := by positivity
  refine ⟨?_,?_,?_⟩
  · rw [←literal F hr hr₁ t z.1 z.2]
    change ‖z.2+∑ i,weights p q L r t i • A i‖≤_
    calc
      _ ≤ ‖z.2‖+‖∑ i,weights p q L r t i • A i‖ := norm_add_le _ _
      _ ≤ ‖z‖+D*(M*(1+‖z‖)) :=
        add_le_add (norm_snd_le _) ((read_bound A (weights p q L r t) hG).trans
          (mul_le_mul_of_nonneg_right hW (mul_nonneg hM hz)))
      _ ≤ _ := by
        unfold M₀
        nlinarith only [norm_nonneg z]
  · unfold velocity
    refine ((read_bound A (rates p q L r t) hG).trans
      (mul_le_mul_of_nonneg_right hR (mul_nonneg hM hz))).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hDM hz
  · unfold jacRate
    exact ((read_bound J (rates p q L r t) hN).trans
      (mul_le_mul_of_nonneg_right hR hM)).trans hDM

end
end ColdStartV13.VisitImpulseLocalCompactTrajectory
#print axioms ColdStartV13.VisitImpulseLocalCompactTrajectory.actual
