import ColdStartV13.ActualShiftedPlane
import ColdStartV13.HeatGapSmoothing

/-! # Exact factor-two smoothing of the actual conjugate-force gap -/
namespace ColdStartV13.ActualHeatGapSmoothing

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.HeatEquation
open ColdStartV13.HeatFlowVelocity ColdStartV13.HeatPosteriorUpper
open ColdStartV13.EntropyJacobian ColdStartV13.GaussianFiberTails
open ColdStartV13.ShiftedPosteriorEntropy ColdStartV13.ShiftedPlaneAlgebra ColdStartV13.ShiftedPlane
open ColdStartV13.ActualShiftedPlane ColdStartV13.HeatGapSmoothing ColdStartV13.ScoreAlgebra
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

/-- Eq. (gap-heat) for the actual Gaussian posterior, with no supplied
supporting-plane hypothesis. The remaining integrability hypotheses are
finite posterior entropy/Fisher inputs and finite slope/gap energy. -/
theorem gap_heat_actual {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : E → ℝ} {L : NNReal} (hV : Differentiable ℝ V)
    (hLip : LipschitzWith L (fderiv ℝ V))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hVJ : GaussianJetBound (normalizedDensity V))
    {v ξ : ℝ} (hv : 0 < v) (hξ : 0 < ξ) (hwindow : 2*ξ*v ≤ 1) (z : E)
    (hVμ : Integrable (basePosterior V v z) (gibbs (basePosterior V v z)))
    (hVν : ∀ w : E,
      Integrable (shiftedPosterior V v z w) (gibbs (shiftedPosterior V v z w)))
    (hFisher : MemLp (gradient (basePosterior V v z)) 2 (gibbs (basePosterior V v z)))
    {X G : Ω → E} (hX : Measurable X)
    (hL : μ.map X = posterior (gibbs V) v z)
    (hS : Integrable (gradient V) (posterior (gibbs V) v z)) (hG : Integrable G μ)
    (hD : MemLp (fun ω => G ω-gradient V (X ω)) 2 μ)
    (hfin : ∀ᵐ ω ∂μ, finiteConjugate V (G ω))
    (hB : Integrable (fun ω => forceGap V (X ω) (gradient V (X ω)) (G ω) ξ) μ) :
    finiteConjugate (heatPotential (gibbs V) v) (∫ ω, G ω ∂μ) ∧
      forceGap (heatPotential (gibbs V) v) z (gradient (heatPotential (gibbs V) v) z)
        (∫ ω, G ω ∂μ) ξ ≤
      2*(∫ ω, forceGap V (X ω) (gradient V (X ω)) (G ω) ξ ∂μ) := by
  refine gap_heat_of_shifted_plane hV hLip hIV hv hξ z hX hL hS hG hD hfin hB ?_
  intro w
  have he : (fun ω => conclusionIntegrand V V ξ v (X ω) (G ω) w) =
      fun ω => inner ℝ (G ω) w - forceGap V (X ω) (gradient V (X ω)) (G ω) ξ := by
    funext ω
    simp [conclusionIntegrand,gibbsLogRatio]
  have hI : Integrable (fun ω => conclusionIntegrand V V ξ v (X ω) (G ω) w) μ := by
    rw [he]
    exact (hG.inner_const _).sub hB
  have hp := shifted_plane_actual hV hV.continuous hIV hIV hVJ hVJ
    hv hξ hwindow z w hVμ (hVν w) hFisher hX hL hfin hI
  rw [he] at hp
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  have hh := (gaussian_density_contDiff_pos (gibbs V) hv).2
  rw [Real.log_div (hh z).ne' (hh (z+w)).ne'] at hp
  unfold heatPotential
  linarith only [hp]

end
end ColdStartV13.ActualHeatGapSmoothing
