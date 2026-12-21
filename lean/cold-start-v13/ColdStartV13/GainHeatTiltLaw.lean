import ColdStartV13.GainHeatTilt
import ColdStartV13.GaussianObservation
import ColdStartV13.ObservationDerivatives

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology ENNReal
open ColdStartV13.GaussianConvolution ColdStartV13.GaussianObservation
open ColdStartV13.GibbsCurvature ColdStartV13.GainHeatTilt ColdStartV13.ForceMixing
open ColdStartV13.ObservationDerivatives
open ColdStartV13.GaussianSobolev (V)
open private densityValue_pos smoothedPotential_eq_log_value from ColdStartV13.ObservationDerivatives
open private partition_integrable from ColdStartV13.GaussianSobolev

namespace ColdStartV13.GainHeatTiltLaw

noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem tilted_const_add {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (b : ℝ) (f : X→ℝ) :
    μ.tilted (fun x => b+f x) = μ.tilted f := by
  unfold Measure.tilted
  simp_rw [Real.exp_add]
  rw [integral_const_mul]
  congr 1
  funext x
  rw [mul_div_mul_left _ _ (Real.exp_ne_zero b)]

set_option maxHeartbeats 1000000 in
/-- The potential in the weighted heat-adjoint identity gives the exact
marginal of the normalized noisy linear observation, not a comparison
Gaussian. This also discharges the finite partition premise of Bochner. -/
theorem gain_tilted_observation_eq_gibbs
    (μ : Measure (V ι)) [IsProbabilityMeasure μ] (x : V ι)
    {r g s : ℝ} (hr : 0 < r) (hs : 0 < s) (hvar : s^2+g^2=1) :
    let W := tiltPotential (smoothedPotential μ (r*s)) x (r*g)
    (linearObservationJoint μ x r g s).fst = gibbs W ∧
      Integrable (fun z => Real.exp (-W z)) (volume : Measure (V ι)) := by
  intro W
  let Γ := stdGaussian (V ι)
  let ν := (linearObservationJoint μ x r g s).fst
  let y := fun z => x+(r*g) • z
  let P := smoothedPotential μ (r*s)
  let T := fun z => smoothedPotential μ r x-P (y z)
  have hρ : 0 < r*s := mul_pos hr hs
  have hEq (z : V ι) : likelihoodRatio μ x r g s z = ENNReal.ofReal (Real.exp (T z)) := by
    have hD₁ := densityValue_pos μ hρ (y z)
    have hD₂ := densityValue_pos μ hr x
    change ENNReal.ofReal (densityValue μ (r*s) (y z)/densityValue μ r x) = _
    congr 1
    unfold T P
    rw [smoothedPotential_eq_log_value μ hr,smoothedPotential_eq_log_value μ hρ]
    rw [show -Real.log (densityValue μ r x) - -Real.log (densityValue μ (r*s) (y z)) =
      Real.log (densityValue μ (r*s) (y z))-Real.log (densityValue μ r x) by ring,
      ← Real.log_div hD₁.ne' hD₂.ne',Real.exp_log (div_pos hD₁ hD₂)]
  have hν : ν = Γ.withDensity (fun z => ENNReal.ofReal (Real.exp (T z))) := by
    unfold ν Γ
    rw [linearObservation_marginal μ x g hr hs hvar,funext hEq]
  let : IsProbabilityMeasure (linearObservationJoint μ x r g s) :=
    scalarObservation_probability μ x hr g s
  have hνone : ν Set.univ = 1 := by unfold ν; exact measure_univ
  have hT : Continuous T := continuous_const.sub ((smoothedPotential_contDiff μ hρ).continuous.comp
    (show Continuous y by unfold y; fun_prop))
  have hmass : (∫⁻ z, ENNReal.ofReal (Real.exp (T z)) ∂Γ) = 1 := by
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← hν]
    exact hνone
  have hTpos : 0 ≤ᵐ[Γ] (fun z => Real.exp (T z)) := ae_of_all _ (fun _ => Real.exp_nonneg _)
  have hTi : Integrable (fun z => Real.exp (T z)) Γ :=
    ⟨(Real.continuous_exp.comp hT).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hTpos).mpr (by rw [hmass]; exact ENNReal.one_lt_top)⟩
  have hI : (∫ z, Real.exp (T z) ∂Γ) = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hTi hTpos
    rw [hmass] at h
    have hp : 0 ≤ (∫ z, Real.exp (T z) ∂Γ) := integral_nonneg (fun _ => Real.exp_nonneg _)
    simpa only [ENNReal.toReal_ofReal hp,ENNReal.toReal_one] using congrArg ENNReal.toReal h
  have hνΓ : ν = Γ.tilted T := by rw [Measure.tilted,hI]; simp only [div_one]; exact hν
  have hAct : ν = gibbs W := by
    rw [hνΓ]
    change (stdGaussian (V ι)).tilted T = _
    rw [← ColdStartV13.GaussianSobolev.gaussian_eq_stdGaussian,
      ColdStartV13.GaussianSobolev.gaussian]
    change ((volume : Measure (V ι)).tilted (fun z => -ColdStartV13.GaussianSobolev.potential z)).tilted T =
      gibbs W
    rw [tilted_tilted partition_integrable]
    have hA : ((fun z : V ι => -ColdStartV13.GaussianSobolev.potential z)+T) =
        fun z => smoothedPotential μ r x+(-W z) := by
      funext z
      change -ColdStartV13.GaussianSobolev.potential z+(smoothedPotential μ r x-P (y z)) =
        smoothedPotential μ r x+(-(ColdStartV13.GaussianSobolev.potential z+P (y z)))
      ring
    rw [hA,tilted_const_add]
    rfl
  refine ⟨hAct,?_⟩
  by_contra hn
  have hg : gibbs W = 0 := tilted_of_not_integrable hn
  rw [hAct,hg] at hνone
  simp at hνone

end
end ColdStartV13.GainHeatTiltLaw
