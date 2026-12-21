import ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity

namespace ColdStartV13.VisitGaussianAbsoluteDensityIntegrable
open MeasureTheory ProbabilityTheory
open ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_gaussian_absolute_density {a : ℝ} (ha : 0 < a) :
    Integrable (fun o : E => Real.exp (-(a/2)*‖o‖^2)) volume := by
  let η := a⁻¹
  have hη : 0 < η := inv_pos.mpr ha
  let c := (Real.sqrt (2*Real.pi*η))⁻¹ ^ Module.finrank ℝ E
  have hc : 0 < c := by dsimp [c]; positivity
  have hD : (stdGaussian E).map (fun o : E => Real.sqrt η • o) =
      (volume : Measure E).withDensity (fun z => ENNReal.ofReal
        (c*Real.exp (-(a/2)*‖z‖^2))) := by
    rw [map_sqrt_smul_stdGaussian_eq_withDensity η hη]
    congr 1
    funext z
    congr 2
    unfold η
    field_simp
  have hM : (∫⁻ z : E, ENNReal.ofReal (c*Real.exp (-(a/2)*‖z‖^2)) ∂volume) = 1 := by
    have h := congrArg (fun μ : Measure E => μ Set.univ) hD.symm
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.map_apply
      (show Measurable (fun o : E => Real.sqrt η • o) from by fun_prop) MeasurableSet.univ] at h
    simpa using h
  have hI : Integrable (fun o : E => c*Real.exp (-(a/2)*‖o‖^2)) volume := by
    refine ⟨(show Measurable (fun o : E => c*Real.exp (-(a/2)*‖o‖^2)) from by fun_prop).aestronglyMeasurable,?_⟩
    rw [HasFiniteIntegral]
    have he (x : E) : ‖c*Real.exp (-(a/2)*‖x‖^2)‖ₑ = ENNReal.ofReal (c*Real.exp (-(a/2)*‖x‖^2)) := by rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    simp_rw [he]
    rw [hM]
    exact ENNReal.one_lt_top
  simpa [hc.ne'] using hI.const_mul c⁻¹

end
end ColdStartV13.VisitGaussianAbsoluteDensityIntegrable
