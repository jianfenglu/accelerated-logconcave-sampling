import ColdStartV13.HeatPosteriorLowerOnly
import ColdStartV13.GibbsTransportAllLaws

/-!
# De Bruijn from finite entropy for positive lower curvature

The finite-second-moment premises of the actual Gaussian heat-law theorem
are deduced from a strictly positive lower curvature and finite initial KL.
At h=0 finite KL need not give a second moment; the lower dissipation
and positive-time Fisher finiteness do not need this derivative bridge.
-/

namespace ColdStartV13.HeatPositiveCurvatureDeBruijn

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.GibbsMode ColdStartV13.GibbsFourthMoment
open ColdStartV13.GibbsTransportAllLaws ColdStartV13.GaussianConvolution
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.HeatEntropyDrop ColdStartV13.HeatPosteriorLowerOnly
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "checked_transport_quadratic%" proof:ident : term => do
  let mod := `ColdStartV13.GibbsTransportAllLaws
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ proof.getId))

/-- Actual second moments of both laws follow from finite initial KL and
positive strong convexity of the sole Gibbs reference. -/
theorem heat_initial_second_moments (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {h : ℝ} (hh : 0 < h) (hW : Continuous W)
    (hsc : StrongConvexOn univ h W) (hK : klDiv p (gibbs W) ≠ ∞) :
    MemLp (id : E → E) 2 p ∧ MemLp (id : E → E) 2 (gibbs W) := by
  obtain ⟨y,hy⟩ := exists_strongConvexMode hh hW hsc
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability (gibbs_integrable_of_mode hh hsc hW y hy)
  exact ⟨numerator_memLp_two_of_entropy_exp_moment p (gibbs W) hK (by positivity : 0 < h/8) y
      ((checked_transport_quadratic% gibbs_exp_quadratic_of_mode) hh hW hsc y hy),
    (gibbs_fourth_moment_of_mode hh hW hsc y hy).mono_exponent (by norm_num)⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem actual_negLogDensity_eq (p : Measure E) {v : ℝ} (hv : 0 < v) :
    (fun y => -Real.log (density p v y)) = smoothedPotential p (Real.sqrt v) := by
  funext y
  simp only [density,HeatEquation.prefactor,normalizer,weight,smoothedPotential,
    Real.sq_sqrt hv.le,norm_sub_rev y]

/-- The observation score and the heat-law score use the same genuine
Fisher integral, including at weak moment assumptions. -/
theorem observedFisher_eq_heatFisher (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {v : ℝ} (hv : 0 < v) :
    (observedFisher p q (Real.sqrt v)).toReal = relativeFisher p q v := by
  rw [observedFisher_toReal p q (Real.sqrt_pos.mpr hv),relativeFisher]
  have hRatio : RelativeDeBruijn.logRatio (density p v) (density q v) =
      smoothedPotential q (Real.sqrt v) - smoothedPotential p (Real.sqrt v) := by
    rw [← actual_negLogDensity_eq q hv,← actual_negLogDensity_eq p hv]
    funext y
    simp [RelativeDeBruijn.logRatio,sub_eq_add_neg,add_comm]
  rw [hRatio,observedLaw_eq_map,heatLaw]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change ‖fderiv ℝ (smoothedPotential q (Real.sqrt v)) y -
    fderiv ℝ (smoothedPotential p (Real.sqrt v)) y‖^2 =
    ‖fderiv ℝ (smoothedPotential q (Real.sqrt v) - smoothedPotential p (Real.sqrt v)) y‖^2
  rw [fderiv_sub
    ((smoothedPotential_contDiff q (Real.sqrt_pos.mpr hv)).differentiable (by norm_num) y)
    ((smoothedPotential_contDiff p (Real.sqrt_pos.mpr hv)).differentiable (by norm_num) y)]

/-- Both positive-time entropy and Fisher are finite, the exact kinetic
derivative is −I/2, and the lower entropy loss needs no further premise.
The input p is an arbitrary probability law with finite canonical KL. -/
theorem ct_heat_positiveCurvature (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {h v : ℝ} (hh : 0 < h) (hW : Continuous W)
    (hsc : StrongConvexOn univ h W) (hv : 0 < v)
    (hK : klDiv p (gibbs W) ≠ ∞) :
    klDiv (heatLaw p v) (heatLaw (gibbs W) v) ≠ ∞ ∧
    observedFisher p (gibbs W) (Real.sqrt v) ≠ ∞ ∧
    HasDerivAt (fun t => (klDiv (heatLaw p t) (heatLaw (gibbs W) t)).toReal)
      (-(relativeFisher p (gibbs W) v)/2) v ∧
    (1+h*v)*v/2 * relativeFisher p (gibbs W) v ≤
      (klDiv p (gibbs W)).toReal -
        (klDiv (heatLaw p v) (heatLaw (gibbs W) v)).toReal := by
  obtain ⟨y,hy⟩ := exists_strongConvexMode hh hW hsc
  have hIW := gibbs_integrable_of_mode hh hsc hW y hy
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
  obtain ⟨hp,hq⟩ := heat_initial_second_moments p hh hW hsc hK
  obtain ⟨hKout,hderiv⟩ := gaussian_relative_deBruijn_law p (gibbs W) hp hq hv
  obtain ⟨hIout,hLower⟩ := ct_heat_lowerOnly p hW hIW hh.le hsc hv hK
  rw [observedFisher_eq_heatFisher p (gibbs W) hv] at hLower
  exact ⟨hKout,hIout,hderiv,hLower⟩

end
end ColdStartV13.HeatPositiveCurvatureDeBruijn
