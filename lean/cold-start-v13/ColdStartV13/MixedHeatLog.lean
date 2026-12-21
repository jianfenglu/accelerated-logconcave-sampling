import ColdStartV13.HeatLogMoment
import ColdStartV13.ComparisonEndpointDensities

/-! Vary both priors and the common heat variance in the exact endpoint
log ratio. Integrability uses only prior second-moment envelopes and
observed L², so it is invariant under the chosen coupling. -/
namespace ColdStartV13.MixedHeatLog
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.HeatLogMoment ColdStartV13.HeatEquation
open ColdStartV13.ComparisonEndpointDensities
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {A Ω E : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem mixed_heat_log_density_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (κ : Kernel A E) [IsMarkovKernel κ] {θ : Ω→A} (hθ : Measurable θ)
    {v : A→ℝ} (hv : Measurable v) {Y : Ω→E} (hY : Measurable Y) (hY2 : MemLp Y 2 μ)
    {a b K : ℝ} (ha : 0<a)
    (hW : ∀ᵐ z ∂μ, a ≤ v (θ z) ∧ v (θ z) ≤ b)
    (hP : ∀ᵐ z ∂μ, MemLp (id : E→E) 2 (κ (θ z)) ∧
      (∫ x, ‖x‖^2 ∂κ (θ z)) ≤ K) :
    Integrable (fun z => Real.log (density (κ (θ z)) (v (θ z)) (Y z))) μ := by
  let C := |Real.log (prefactor E a)|+|Real.log (prefactor E b)|
  have hm : Measurable (fun z => Real.log (density (κ (θ z)) (v (θ z)) (Y z))) :=
    Real.measurable_log.comp ((measurable_density_of_kernel κ hv).comp (hθ.prodMk hY))
  have hI := (integrable_const C).add
    (((integrable_const K).add (hY2.integrable_norm_pow' (p:=2))).div_const a)
  refine hI.mono' hm.aestronglyMeasurable ?_
  filter_upwards [hW,hP] with z hz hzP
  rw [Real.norm_eq_abs]
  change |Real.log (density (κ (θ z)) (v (θ z)) (Y z))| ≤ C+(K+‖Y z‖^2)/a
  apply (heat_log_density_bound_second _ hzP.1 ha hz.1 hz.2 _).trans
  exact add_le_add_right (div_le_div_of_nonneg_right (add_le_add_left hzP.2 _) ha.le) _

theorem mixed_heat_log_ratio_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (κ η : Kernel A E) [IsMarkovKernel κ] [IsMarkovKernel η]
    {θ : Ω→A} (hθ : Measurable θ) {v : A→ℝ} (hv : Measurable v)
    {Y Z : Ω→E} (hY : Measurable Y) (hZ : Measurable Z)
    (hY2 : MemLp Y 2 μ) (hZ2 : MemLp Z 2 μ)
    {a b K K' : ℝ} (ha : 0<a) (hW : ∀ᵐ z ∂μ, a ≤ v (θ z) ∧ v (θ z) ≤ b)
    (hκ : ∀ᵐ z ∂μ, MemLp (id : E→E) 2 (κ (θ z)) ∧
      (∫ x, ‖x‖^2 ∂κ (θ z)) ≤ K)
    (hη : ∀ᵐ z ∂μ, MemLp (id : E→E) 2 (η (θ z)) ∧
      (∫ x, ‖x‖^2 ∂η (θ z)) ≤ K') :
    Integrable (fun z => Real.log (density (κ (θ z)) (v (θ z)) (Y z) /
      density (η (θ z)) (v (θ z)) (Z z))) μ := by
  refine ((mixed_heat_log_density_integrable μ κ hθ hv hY hY2 ha hW hκ).sub
    (mixed_heat_log_density_integrable μ η hθ hv hZ hZ2 ha hW hη)).congr ?_
  filter_upwards [hW] with z hz
  have hv' := lt_of_lt_of_le ha hz.1
  exact (Real.log_div ((gaussian_density_contDiff_pos (κ (θ z)) hv').2 _).ne'
    ((gaussian_density_contDiff_pos (η (θ z)) hv').2 _).ne').symm

end
end ColdStartV13.MixedHeatLog

