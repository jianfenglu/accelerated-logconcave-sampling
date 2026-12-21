import ColdStartV13.VisitSelectedSpectralTransport
import ColdStartV13.VisitPhysicalMomentumLower
import ColdStartV13.VisitSpectralEvent

/-! Equality, not just a norm comparison, of the actual Appendix B selected
derivative and the conditional precision operator tested by the OU argument. -/
namespace ColdStartV13.VisitPhysicalSelectedOperator
open MeasureTheory ProbabilityTheory Filter Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitSelectedMomentumQ ColdStartV13.VisitSelectedSpectralTransport
open ColdStartV13.VisitPhysicalMomentumMatrix ColdStartV13.VisitPhysicalMomentumLower
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMomentumForm
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitClockPayoffFubini ColdStartV13.VisitGaussianFibreClock
open ColdStartV13.VisitParametricGaussianHessian ColdStartV13.VisitSpectralEvent
open scoped RealInnerProductSpace ContDiff ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X
local notation "Op" => (X →L[ℝ] X)
local notation "Mat" => (EuclideanSpace ℝ (I×I))

theorem selected_block_eq_physical_operator (κ : Kernel X X) [IsMarkovKernel κ] (A : X→ℝ)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : a+1≤v)
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχ0 : ∀ p,0≤χ p)
    (hG : ∀ p∈Icc a (a+1), ContDiff ℝ 2 (Function.uncurry
      (relativeJointLog κ A (exp (-ouPrecisionClock c v p)*absoluteGain c v)))) (x o : X) :
    let w := fun p => momScore (Function.uncurry
      (relativeJointLog κ A (exp (-ouPrecisionClock c v p)*absoluteGain c v)))
    selectedBlock w c a v χ o x = physicalClockOperator (κ x) χ c a (a+1) v o := by
  dsimp only
  rw [selected_block_is_physical_Q_average κ A hc hc' ha hv χ x o hG]
  let g := fun q : ℝ×X => qCoordinates (physicalMomentumPotential (κ x) c q.1)
    (lowerMomentum c v q.1 o q.2)
  change (∫ q, toOperator (g q) ∂(bumpLaw a χ).prod Γ) = _
  rw [bump_prod_operator_integral a χ hχ hχ0 g]
  unfold physicalClockOperator physicalClockT upperAverage
  congr 1
  apply integral_congr_ae
  have hm : ∀ᵐ q : ℝ×X ∂(volume.restrict (Icc a (a+1))).prod Γ, q.1∈Icc a (a+1) :=
    (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Icc a (a+1))) (ν:=Γ)).ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hm] with q hq
  change χ q.1 • qCoordinates (physicalMomentumPotential (κ x) c q.1) _ =
    χ q.1 • fibreQ (κ x) _ _ (q.1,_)
  rw [fibreQ_is_actual (κ x) hc hc' (ha.trans hq.1)]
  rfl

end
end ColdStartV13.VisitPhysicalSelectedOperator
