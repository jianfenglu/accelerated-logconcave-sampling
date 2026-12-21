import ColdStartV13.VisitDriverDecoderNoise
import ColdStartV13.VisitDriverMeasurableCore
import ColdStartV13.ModerateDecoderTransfer

/-! The actual driver ignores the incoming momentum in its decoder. Convert
the verified original-tape position-marginal statement into the exact
decoder Markov kernel consumed by the downstream telescope. -/
namespace ColdStartV13.V0704DecoderKernelGlue
open MeasureTheory ProbabilityTheory VisitArrayConditioning VisitController VisitGaussianSupply
open VisitDriverReadout VisitDriverTape VisitDriverMeasurable VisitDriverDecoderNoise
open GaussianPosterior ModerateDecoderTransfer TVTransfer
noncomputable section
variable {p d : ℕ}
local notation "E" => Space d

theorem actual (q L e : ℝ) (n : ℕ) {g : Vec d→Vec d} (hg : Measurable g)
    (π : Measure E) [IsProbabilityMeasure π] (w : E×E) {c : ℝ}
    (h : eventTV ((baseMeasure d).map (fun ω=>decoderMap (p:=p) q L e n g ((w.1,0),ω)))
      (GaussianConvolution.posterior π 1 w.1)≤c) :
    eventTV (blockKernel (decoderMap (p:=p) q L e n g) w) (idealDecoder π w)≤c := by
  have hR := decoderMap_measurable (p:=p) q L e n g (bareLeaf_measurable _ _ _ hg)
  rw [blockKernel_apply hR,idealDecoder,Kernel.comap_apply,posteriorKernel_apply]
  exact h

end
end ColdStartV13.V0704DecoderKernelGlue
#print axioms ColdStartV13.V0704DecoderKernelGlue.actual
