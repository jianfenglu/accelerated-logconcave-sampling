import ColdStartV13.VisitEdropNativePreNoiseLaw

namespace ColdStartV13.VisitEdropActualPostNoise
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonMomentStep
open ColdStartV13.VisitOuterArithmetic ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.PhysicalLengthReplay ColdStartV13.RandomLengthDisintegration
open ColdStartV13.ComparisonEndpointKernels
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- Fresh actual current scalar pair, keeping all previous realized
lengths fixed. The two new Gaussian noises are exactly the defining
ones of the scheduled next phase. -/
theorem current (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (history : ℕ→ℝ×ℝ) (g₁ g₂ : ℝ) :
    phaseLaw F n ξ (Function.update history j (g₁,g₂)) (j+1) =
      noisyPhase (preNoiseKernel F n ξ j (pastLengths j history,sampleLength (1/16) g₁ g₂))
        (length g₁ g₂) ξ := by
  let a := Function.update history j (g₁,g₂)
  have hj : a j=(g₁,g₂) := by simp [a]
  have hk : pastLengths j a=pastLengths j history := by
    funext i
    have hi : (i:ℕ)≠j := ne_of_lt i.isLt
    unfold pastLengths observedLengths
    simp only [a,Function.update_of_ne hi]
  have hP : phaseLaw F n ξ a j=phaseLaw F n ξ history j :=
    (pastKernel_eq_frozenPhase F n ξ j a).symm.trans
      ((congrArg (pastKernel F n ξ j) hk).trans (pastKernel_eq_frozenPhase F n ξ j history))
  rw [VisitEdropCurrentKernelRead.current F n ξ j history g₁ g₂]
  change noisyPhase
    (beforeNoiseLaw (phaseLaw F n ξ a j) (baseLaw p (n+1) d)
      (length (a j).1 (a j).2) (ColdStartV13.ComparisonPhysicalDraws.frozenImpulse F n (a j).1 (a j).2))
      (length (a j).1 (a j).2) ξ=_
  rw [hj,hP]

/-- Exact original native Ω₁ entropy law, with the actual independent
position and momentum refresh, yields the scheduled comparison phase
for this very history. No terminal KL estimate is asserted here. -/
theorem native (C : Data d) (hh : h≤C.k) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ : ℝ) :
    phaseLaw C.frame h ξ (Function.update history (jstep+1) (g₁,g₂)) (jstep+2) =
      noisyPhase (VisitImpulseNativeExactClockTerms.impulseLaw C h ξ history jstep time g₁ g₂)
        (length g₁ g₂) ξ := by
  rw [VisitEdropNativePreNoiseLaw.actual C hh ξ history jstep time g₁ g₂]
  exact current C.frame h ξ (jstep+1) history g₁ g₂

end
end ColdStartV13.VisitEdropActualPostNoise
#print axioms ColdStartV13.VisitEdropActualPostNoise.current
#print axioms ColdStartV13.VisitEdropActualPostNoise.native
