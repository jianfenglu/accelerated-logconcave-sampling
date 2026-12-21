import ColdStartV13.FallbackGaussianTape
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0107FallbackCore
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.FallbackGaussianTape ColdStartV13.FallbackQueryAccounting
open ColdStartV13.ApproxLMCTransfer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] [BorelSpace E] in
theorem initial_preserving (n : ℕ) :
    MeasurePreserving (initial (E:=E) n) (tapeLaw n) (stdGaussian E) := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
    exact ih.comp (measurePreserving_fst (μ:=tapeLaw (E:=E) n) (ν:=stdGaussian E))

/-- Including the actual counted proximal oracle path, not merely the endpoint
of an independently postulated Markov chain. -/
theorem counted_readout_preserving (V : E → ℝ) (hgV : Measurable (gradient V))
    (T : E →L[ℝ] E) (ell h : ℝ) (j n : ℕ) :
    MeasurePreserving (fun w : Tape E n =>
        T (countedLMCPath V ell h j (initial n w) (draws n w)).2)
      (tapeLaw n) ((lmcLaw (proximalSearchDrift V ell j) h n).map T) := by
  let g := proximalSearchDrift V ell j
  have hg : Measurable g := proximalSearchDrift_measurable hgV _ _
  simpa only [counted_path_endpoint,Function.comp_def] using
    (⟨T.continuous.measurable,rfl⟩ :
      MeasurePreserving T (lmcLaw g h n) ((lmcLaw g h n).map T)).comp
        (⟨endpoint_measurable g hg h n,endpoint_law g hg h n⟩ :
          MeasurePreserving (endpoint g h n) (tapeLaw n) (lmcLaw g h n))

end
end ColdStartV13.V0107FallbackCore

#assert_standard_axioms ColdStartV13.V0107FallbackCore.initial_preserving
#assert_standard_axioms ColdStartV13.V0107FallbackCore.counted_readout_preserving
