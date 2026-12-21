import ColdStartV13.VisitSpareReadNormalization
import ColdStartV13.VisitMomentumRegression

/-! The exact conditional spare fibre law, expressed on both the
manuscript unnormalized retained contraction and the physical
stationary OU-normalized latent. -/
namespace ColdStartV13.VisitSourceSpareFibreLaw
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitSpareReadNormalization
open ColdStartV13.HeatTail ColdStartV13.VisitMomentumRegression
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)

def sourceSpareRow (c p : ℝ) (m : V I) (z : S) : V I :=
  (√(spareVariance c p)/(1-c)) • (z.1-m) + √(1-(retainedGain c p)^2) • z.2

def fixedRetainedPrior (prior : Measure (V I)) (c : ℝ) (m : V I) : Measure (V I) :=
  prior.map (retainedResidual c m)

theorem fixedRetainedPrior_probability (prior : Measure (V I)) [IsProbabilityMeasure prior]
    (c : ℝ) (m : V I) : IsProbabilityMeasure (fixedRetainedPrior prior c m) := by
  have h : Measurable (retainedResidual c m) := by unfold retainedResidual; fun_prop
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance

theorem source_spare_fibre_stationary_mixture (prior : Measure (V I)) [IsProbabilityMeasure prior] {c p : ℝ} (hc : c < 1) (m : V I) :
    let ν := fixedRetainedPrior prior c m
    (prior.prod Γ).map (sourceSpareRow c p m) =
      (ν.prod Γ).map (fun z : S => retainedGain c p • z.1+√(1-(retainedGain c p)^2) • z.2) := by
  let F := retainedResidual c m
  let O := fun z : S => retainedGain c p • z.1+√(1-(retainedGain c p)^2) • z.2
  have hF : Measurable F := by unfold F retainedResidual; fun_prop
  have hO : Measurable O := by unfold O; fun_prop
  change _ = ((prior.map F).prod Γ).map O
  rw [show (prior.map F).prod Γ = (prior.prod Γ).map (Prod.map F id) by
      simpa only [Measure.map_id] using Measure.map_prod_map prior Γ hF measurable_id,
    Measure.map_map hO (hF.prodMap measurable_id)]
  congr 1
  funext z
  change sourceSpareRow c p m z = retainedGain c p • retainedResidual c m z.1 +
    √(1-(retainedGain c p)^2) • z.2
  rw [retainedResidual,smul_smul,normalized_gain_coefficient hc]
  rfl

theorem source_spare_fibre_heatLaw (prior : Measure (V I)) [IsProbabilityMeasure prior] {c p : ℝ} (hc : c < 1) (m : V I) :
    let ν := fixedRetainedPrior prior c m
    (prior.prod Γ).map (sourceSpareRow c p m) =
      heatLaw (ν.map (fun y => retainedGain c p • y)) (1-(retainedGain c p)^2) := by
  let ν := fixedRetainedPrior prior c m
  let : IsProbabilityMeasure ν := fixedRetainedPrior_probability prior c m
  change (prior.prod Γ).map (sourceSpareRow c p m) = physicalMomentumLaw ν c p
  rw [source_spare_fibre_stationary_mixture prior hc m,physical_law_is_absolute_observation]
  rfl

theorem source_spare_fibre_matches_physical (prior : Measure (V I)) [IsProbabilityMeasure prior]
    {c p : ℝ} (hc : c < 1) (m : V I) :
    (prior.prod Γ).map (sourceSpareRow c p m) = physicalMomentumLaw (fixedRetainedPrior prior c m) c p :=
  source_spare_fibre_heatLaw prior hc m

end
end ColdStartV13.VisitSourceSpareFibreLaw
open ColdStartV13.VisitSourceSpareFibreLaw
#print axioms source_spare_fibre_stationary_mixture
#print axioms source_spare_fibre_heatLaw
#print axioms source_spare_fibre_matches_physical
