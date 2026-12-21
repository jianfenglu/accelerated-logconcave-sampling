import ColdStartV13.GibbsLowerCurvatureLogSobolev
import ColdStartV13.HeatPosteriorUpper

/-!
# Exact posterior upper heat-dissipation inequality for C¹ Gibbs priors

The actual posterior likelihood is the prior likelihood up to normalization.
Apply the proved lower-curvature-only Gibbs LSI at curvature h+1/v and
integrate via the actual posterior kernel. No prior moment or upper-curvature
bound occurs in this result, and h=0 is allowed.
-/

namespace ColdStartV13.HeatPosteriorGibbsLSI

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.GibbsLikelihoodLogSobolev
open ColdStartV13.GibbsLowerCurvatureLogSobolev ColdStartV13.HeatPosteriorUpper
open ColdStartV13.HeatEndpoint ColdStartV13.HeatTail
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
/-- Two genuine Gibbs densities differ by their actual potential difference
as an exponential tilt. Both normalization and tilt integrability are exact. -/
theorem gibbs_eq_tilted_gibbs {U V : E → ℝ}
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E)) :
    Integrable (fun x => Real.exp (V x-U x)) (gibbs V) ∧
      (gibbs V).tilted (fun x => V x-U x) = gibbs U := by
  constructor
  · unfold gibbs
    apply (integrable_tilted_iff hIV _).2
    convert hIU using 1
    funext x
    rw [smul_eq_mul,← Real.exp_add]
    congr 1
    ring
  · unfold gibbs
    rw [tilted_tilted hIV]
    congr 1
    funext x
    change -V x + (V x-U x) = -U x
    ring

/-- Establish the analytic Gibbs entropy–Fisher premise with its exact
source domain: arbitrary C¹ numerator and lower-curvature-only C¹ reference. -/
theorem gibbs_entropyFisherPrinciple : GibbsEntropyFisherPrinciple E := by
  intro U V m hm hU hV hIU hIV hsc
  obtain ⟨hℓ,hTilt⟩ := gibbs_eq_tilted_gibbs hIU hIV
  have hk := gibbs_kl_tilted_lowerOnly hm hV.continuous hsc (hV.sub hU) hℓ
  rw [likelihoodFisher,hTilt] at hk
  convert hk using 2
  unfold gibbsFisher gibbsLogRatio
  simp_rw [fderiv_add_const]

/-- The precise v13 upper coefficient for positive C¹ Gibbs priors.
The reference has only lower curvature; h=0 and infinite I₀ are allowed. -/
theorem meanPosteriorKL_le_gibbsFisher
    (U V : E → ℝ) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {h v : ℝ} (hh : 0 ≤ h) (hv : 0 < v) (hcurv : StrongConvexOn univ h V) :
    meanPosteriorKL (gibbs U) (gibbs V) v ≤
      ENNReal.ofReal (v/(2*(1+h*v))) * gibbsFisher U V (gibbs U) :=
  meanPosteriorKL_le_gibbsFisher_of_LSI gibbs_entropyFisherPrinciple U V hU hV hIU hIV hh hv hcurv

/-- The finite real entropy-drop form of the exact same upper bound. -/
theorem ct_heat_upper_gibbs
    (U V : E → ℝ) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {h v : ℝ} (hh : 0 ≤ h) (hv : 0 < v) (hcurv : StrongConvexOn univ h V)
    (hK : klDiv (gibbs U) (gibbs V) ≠ ∞) (hF : gibbsFisher U V (gibbs U) ≠ ∞) :
    (klDiv (gibbs U) (gibbs V)).toReal -
      (klDiv (heatLaw (gibbs U) v) (heatLaw (gibbs V) v)).toReal ≤
        (v/(2*(1+h*v))) * (gibbsFisher U V (gibbs U)).toReal :=
  ct_heat_upper_of_LSI gibbs_entropyFisherPrinciple U V hU hV hIU hIV hh hv hcurv hK hF

end
end ColdStartV13.HeatPosteriorGibbsLSI
