import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatTail
import ColdStartV13.HeatPosteriorUpper

/-! Discharge the literal likelihood integrability used by the crossed plane. -/
namespace ColdStartV13.KineticLikelihood
open MeasureTheory ProbabilityTheory InformationTheory Filter
open ColdStartV13.HeatTail ColdStartV13.GibbsCurvature ColdStartV13.HeatPosteriorUpper
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

/-- Finite original Gibbs entropy makes the smooth representative of
the exactly same log likelihood integrable. -/
theorem gibbs_logRatio_integrable {U V : E→ℝ} (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hF : klDiv (gibbs U) (gibbs V) ≠ ⊤) :
    Integrable (gibbsLogRatio U V) (gibbs U) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  exact (klDiv_ne_top_iff.mp hF).2.congr (gibbsLogRatio_ae U V hU hIU hIV)

/-- Positive fixed variance yields a quadratic log-density envelope
under any test law with a finite second moment. -/
theorem heat_logDensity_pullback (p : Measure E) [IsProbabilityMeasure p]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v)
    {X : Ω→E} (hX : MemLp X 2 μ) :
    Integrable (fun z => Real.log (HeatEquation.density p v (X z))) μ := by
  obtain ⟨C,hC,hB⟩ := HeatTail.log_density_le_growth p hv le_rfl
  have hI := (((memLp_const (1:ℝ)).add hX.norm).integrable_norm_pow' (p:=2)).const_mul C
  have hD : Continuous (fun z => Real.log (HeatEquation.density p v z)) :=
    (HeatEquation.gaussian_density_contDiff_pos p hv).1.continuous.log
      (fun z => ((HeatEquation.gaussian_density_contDiff_pos p hv).2 z).ne')
  refine hI.mono' (hD.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  have HH := hB v ⟨le_rfl,le_rfl⟩ (X z)
  change ‖Real.log (HeatEquation.density p v (X z))‖ ≤ C*‖1+‖X z‖‖^2
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1+‖X z‖)]
  exact HH

/-- The genuine mixed log likelihood for a randomized endpoint plan.
No integrability is assumed apart from the genuine second moments. -/
theorem mixed_heat_log_integrable (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (Γ : Measure (E×E)) [IsFiniteMeasure Γ] {v : ℝ} (hv : 0 < v)
    (hX : MemLp (id : E→E) 2 Γ.fst) (hY : MemLp (id : E→E) 2 Γ.snd) :
    Integrable (fun z : E×E => Real.log (HeatEquation.density p v z.1)-
      Real.log (HeatEquation.density q v z.2)) Γ :=
  (heat_logDensity_pullback p hv (hX.comp_of_map measurable_fst.aemeasurable)).sub
    (heat_logDensity_pullback q hv (hY.comp_of_map measurable_snd.aemeasurable))

end
end ColdStartV13.KineticLikelihood

#print axioms ColdStartV13.KineticLikelihood.gibbs_logRatio_integrable
#print axioms ColdStartV13.KineticLikelihood.mixed_heat_log_integrable

#assert_standard_axioms ColdStartV13.KineticLikelihood.gibbs_logRatio_integrable
#assert_standard_axioms ColdStartV13.KineticLikelihood.heat_logDensity_pullback
#assert_standard_axioms ColdStartV13.KineticLikelihood.mixed_heat_log_integrable
