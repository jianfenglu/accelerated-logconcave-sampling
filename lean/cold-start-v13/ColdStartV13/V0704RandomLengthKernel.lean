import ColdStartV13.V0704ComparisonPhase

/-! Disintegrate and recombine the actual random-length comparison kernel.
Use the original law of both length seeds and the genuine innovation law. -/
namespace ColdStartV13.V0704RandomLengthKernel
open MeasureTheory ProbabilityTheory VisitArrayConditioning VisitOuterArithmetic
open ComparisonTableTree ComparisonPhysicalDraws ScheduledComparisonLaw PhysicalLengthReplay
open VisitIdealDriverStep FixedHistoryKernel RandomLengthDisintegration KineticLengthHistoryLaw
open TVTransfer V0704PhaseArithmetic V0704MixLaws
noncomputable section
variable {p d : ℕ} {q L : ℝ}

theorem compare (F : Frame p q L (Space d)) (n : ℕ) (θ : ℝ) (w : Space d×Space d)
    (A : Kernel ℝ (Space d×Space d)) [IsMarkovKernel A] {c : ℝ}
    (h : ∀ u v : ℝ,
      let s := sampleLength (1/16) u v
      eventTV (A s) (phaseRead w.1 (s/2) θ ((baseLaw p (n+1) d).map
        (fun z=>frozenImpulse F n u v (w,z))))≤c) :
    eventTV (A ∘ₘ lengthScalarLaw) (idealStep F n θ w)≤c := by
  let s := fun z : ℝ×ℝ=>sampleLength (1/16) z.1 z.2
  have hs : Measurable s := by unfold s sampleLength;fun_prop
  let R := fun z : ℝ×Innovation p n d=>physicalAtLength F n θ (z.1,w,z.2)
  have hR : Measurable R := (physicalAtLength_continuous F n θ).measurable.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  let B := frozenKernel (innovationLaw p n d) R hR
  let : IsMarkovKernel B := by unfold B;infer_instance
  have h2 : B ∘ₘ lengthScalarLaw=idealStep F n θ w :=
    (mix_frozen lengthScalarLaw (innovationLaw _ _ _) R hR).trans (idealStep_apply F n θ w).symm
  have hLocal (z : ℝ×ℝ) : eventTV (A (s z)) (B (s z))≤c := by
    have H := h z.1 z.2
    dsimp only at H
    rw [V0704ComparisonPhase.scheduled_read F n θ w] at H
    exact H
  have hAvg := V0704LengthMixture.projected_fibres A B hs lengthPairLaw hLocal
  rw [show lengthPairLaw.map s=lengthScalarLaw from rfl,h2] at hAvg
  exact hAvg

end
end ColdStartV13.V0704RandomLengthKernel
#print axioms ColdStartV13.V0704RandomLengthKernel.compare
