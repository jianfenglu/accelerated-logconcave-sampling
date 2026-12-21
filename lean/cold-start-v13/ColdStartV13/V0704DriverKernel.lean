import ColdStartV13.V0704NativeImplementation
import ColdStartV13.V0704ComparisonPhase
import ColdStartV13.VisitIdealDriverStep
import ColdStartV13.V0704DecoderKernelGlue
import ColdStartV13.V0704PhysicalKernelGlue

/-! §5 implementation estimates as the exact two Markov-kernel inequalities
consumed by VisitScheduledActualOutput. Integration is over the true sampled
length-pair law; it does not presume measurability of a TV supremum. -/
namespace ColdStartV13.V0704DriverKernel
open MeasureTheory ProbabilityTheory WithLp
open ClockScheduledHstarPrice VisitGrid VisitController VisitArrayConditioning VisitGaussianSupply
open VisitDriverReadout VisitDriverTape VisitDriverMeasurable VisitDriverDecoderNoise
open VisitPhysicalFibreReadout VisitIdealDriverStep ComparisonTableTree
open VisitOuterArithmetic PhysicalLengthReplay ComparisonLengthContinuous ComparisonPhysicalDraws
open ComparisonMomentStep ScheduledComparisonLaw FixedHistoryKernel RandomLengthDisintegration
open KineticLengthHistoryLaw GibbsCurvature GaussianPosterior ModerateDecoderTransfer
open VisitGaussianV0704Step70LiteralLeafPrice (grad grad_lip)
open V0704PhaseArithmetic (phaseRead)
open TVTransfer V0704MixLaws
noncomputable section
variable {p d : ℕ} {q L : ℝ}
local notation "E" => Space d

/-- The pointwise form in Lemma (implementation), for every scalar length
in the full attainable interval, not merely almost everywhere under its law.
The comparison kernel is written directly in terms of s, not its two seeds. -/
theorem fixed_length :
    ∃ A₀ : ℕ,∀ {d : ℕ} (C : Data d), A₀≤C.A → (∀ y,C.U 0≤C.U y) →
    ∀ (j : ℕ) (w : Space d×Space d) (s : ℝ), s∈Set.Ico (1/32:ℝ) (1/16) →
      let n := C.k/2-1
      let θ := Precision.ξ C.A C.k C.κ
      eventTV (blockKernel (fixedRead (p:=C.p) C.q C.L θ n (grad C) j w) s)
        (fixedStep C.frame n θ s w)≤(Precision.ε₀ C.A C.k)^2*(1+‖w.1‖+‖w.2‖) := by
  obtain ⟨A₀,h⟩ := V0704ScheduledPhysical.actual
  refine ⟨A₀,?_⟩
  intro d C hA hm j w s hs n θ
  have hg := V0704NativeCacheRead.vectorMeasurable (grad_lip C)
  exact (V0704PhysicalKernelGlue.actual C.frame C.p1 n θ hg j w (h C hA hm w.1 w.2 j)).1 s hs

/-- Native unconditioned physical and decoder kernels, on every entering
phase, without local stochastic/coupling/TV certificates among the premises. -/
theorem estimates :
    ∃ A₀ : ℕ,∀ {d : ℕ} (C : Data d), A₀≤C.A → (∀ y,C.U 0≤C.U y) → 1≤d →
    let n := C.k/2-1
    let e := Precision.ε₀ C.A C.k
    let θ := Precision.ξ C.A C.k C.κ
    (∀ (j : ℕ) (w : Space d×Space d),
      eventTV (blockKernel (implementedStep (p:=C.p) C.q C.L θ n (grad C) j) w)
        (VisitIdealDriverStep.idealStep C.frame n θ w)≤e^2*(1+‖w.1‖+‖w.2‖)) ∧
    (∀ (hπ : IsProbabilityMeasure (gibbs (scaledPotential C.U C.a))) (w : Space d×Space d),
      letI := hπ
      eventTV (blockKernel (decoderMap (p:=C.p) C.q C.L e n (grad C)) w)
        (idealDecoder (gibbs (scaledPotential C.U C.a)) w)≤4*e*(Real.sqrt (d:ℝ)+‖w.1‖)) := by
  obtain ⟨A₀,h⟩ := V0704NativeImplementation.implementation
  refine ⟨A₀,?_⟩
  intro d C hA hm hd n e θ
  obtain ⟨phys,dec⟩ := h C hA hm hd
  have hg : Measurable (grad C) := V0704NativeCacheRead.vectorMeasurable (grad_lip C)
  constructor
  · intro j w
    exact (V0704PhysicalKernelGlue.actual C.frame C.p1 n θ hg j w (phys w.1 w.2 j)).2
  · intro hπ w
    let := hπ
    exact V0704DecoderKernelGlue.actual (p:=C.p) C.q C.L e n hg
      (gibbs (scaledPotential C.U C.a)) w (dec w.1)

end
end ColdStartV13.V0704DriverKernel
#print axioms ColdStartV13.V0704DriverKernel.fixed_length
#print axioms ColdStartV13.V0704DriverKernel.estimates
