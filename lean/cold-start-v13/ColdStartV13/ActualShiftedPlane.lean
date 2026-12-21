import ColdStartV13.ActualGaussianSubgradient

/-! # The multidimensional shifted supporting plane on the actual law -/
namespace ColdStartV13.ActualShiftedPlane

open MeasureTheory InformationTheory ProbabilityTheory Set Filter InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.HeatEquation
open ColdStartV13.EntropyJacobian ColdStartV13.GaussianFiberTails
open ColdStartV13.ShiftedPosteriorEntropy ColdStartV13.ShiftedPlaneAlgebra ColdStartV13.ShiftedPlane
open ColdStartV13.ActualGaussianSubgradient
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

/-- V13 Eq. (shifted-plane), with actual Gaussian-smoothed densities and
arbitrary slope coupling. Gaussian first-jet upper bounds are the source
regularity needed by the constructive triangular entropy remedy. -/
theorem shifted_plane_actual {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : E → ℝ} (hU : Differentiable ℝ U) (hV : Continuous V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hUJ : GaussianJetBound (normalizedDensity U))
    (hVJ : GaussianJetBound (normalizedDensity V))
    {v ξ : ℝ} (hv : 0 < v) (hξ : 0 < ξ) (hwindow : 2*ξ*v ≤ 1) (z w : E)
    (hUμ : Integrable (basePosterior U v z) (gibbs (basePosterior U v z)))
    (hVν : Integrable (shiftedPosterior V v z w) (gibbs (shiftedPosterior V v z w)))
    (hFisher : MemLp (gradient (basePosterior U v z)) 2 (gibbs (basePosterior U v z)))
    {X G : Ω → E} (hX : Measurable X)
    (hL : μ.map X = posterior (gibbs U) v z)
    (hdom : ∀ᵐ ω ∂μ, finiteConjugate V (G ω))
    (hi : Integrable (fun ω => conclusionIntegrand U V ξ v (X ω) (G ω) w) μ) :
    (∫ ω, conclusionIntegrand U V ξ v (X ω) (G ω) w ∂μ) ≤
      Real.log (density (gibbs U) v z / density (gibbs V) v (z+w)) := by
  obtain ⟨T,hMap,hJ,hSub⟩ := actual_gaussian_subgradient hU hV hIU hIV hUJ hVJ hv z w
    hUμ hVν hFisher
  let P := gibbs (basePosterior U v z)
  let Q := gibbs (shiftedPosterior V v z w)
  have hXP : μ.map X = P := hL.trans (actual_base_posterior hIU hv z)
  have hTP : P.map T = Q := hMap
  let Y := fun ω => T (X ω)+w
  let addW : E → E := fun x => x+w
  let subW : E → E := fun x => x-w
  have hadd : Measurable addW := measurable_id.add_const w
  have hsub : Measurable subW := measurable_id.sub_const w
  have hY : Measurable Y := hadd.comp (T.measurable.comp hX)
  have hQadd : Q.map addW = posterior (gibbs V) v (z+w) := by
    dsimp only [Q]
    rw [← actual_shifted_posterior hIV hv z w]
    change Measure.map addW (Measure.map subW _) = _
    rw [Measure.map_map hadd hsub]
    have h : addW ∘ subW = id := funext fun x => sub_add_cancel x w
    rw [h,Measure.map_id]
  have hYR : μ.map Y = posterior (gibbs V) v (z+w) := by
    change μ.map (addW ∘ (T ∘ X)) = _
    rw [← Measure.map_map hadd (T.measurable.comp hX),← Measure.map_map T.measurable hX,
      hXP,hTP,hQadd]
  let V' := fun x => V (x+w)
  have hIV' : Integrable (fun x => Real.exp (-V' x)) (volume : Measure E) := hIV.comp_add_right w
  let : IsProbabilityMeasure P :=
    gibbs_probability (basePosterior_integrable hU.continuous hIU hv z)
  have hV' : Continuous V' := hV.comp (continuous_id.add continuous_const)
  let : IsProbabilityMeasure Q :=
    gibbs_probability (basePosterior_integrable hV' hIV' hv z)
  have hWμ : Integrable (quadratic v z) P := quadratic_integrable_of_position
    (base_posterior_position_memLp hIU hv z) v z
  have hY2 : MemLp (id : E → E) 2 Q := base_posterior_position_memLp hIV' hv z
  have hWν : Integrable (quadratic v z) Q := quadratic_integrable_of_position hY2 v z
  have hiU : Integrable U P := by
    have hh : (fun x => basePosterior U v z x - quadratic v z x) = U := by
      funext x
      unfold basePosterior
      ring
    rw [← hh]
    exact hUμ.sub hWμ
  have hiV : Integrable (fun y => V (y+w)) Q := by
    have hh : (fun x => shiftedPosterior V v z w x - quadratic v z x) = fun y => V (y+w) := by
      funext x
      unfold shiftedPosterior
      ring
    rw [← hh]
    exact hVν.sub hWν
  have hiY : Integrable (fun y => V (T y+w)) P :=
    ((show Integrable (fun y => V (y+w)) (P.map T) by rwa [hTP]).comp_measurable T.measurable)
  have hUI : Integrable (fun ω => U (X ω)) μ :=
    (show Integrable U (μ.map X) by rwa [hXP]).comp_measurable hX
  have hVI : Integrable (fun ω => V (Y ω)) μ :=
    (show Integrable (fun y => V (T y+w)) (μ.map X) by rwa [hXP]).comp_measurable hX
  have hJμ : Integrable (fun ω => subgradientCost U v (X ω) (Y ω-w-X ω)) μ := by
    have h := (show Integrable (fun x => subgradientCost U v x (T x-x)) (μ.map X) by
      rwa [hXP]).comp_measurable hX
    change Integrable (fun ω => subgradientCost U v (X ω) (T (X ω)-X ω)) μ at h
    simpa only [Y,add_sub_cancel_right] using h
  have hJmap := integral_map (μ:=μ) hX.aemeasurable
    (f:=fun x => subgradientCost U v x (T x-x))
    (show AEStronglyMeasurable _ (μ.map X) by rw [hXP]; exact hJ.aestronglyMeasurable)
  rw [hXP] at hJmap
  refine shifted_plane_of_entropy_subgradient U V hU.continuous hV hIU hIV hv hξ hwindow z w
    hX hY hL hYR hUI hVI hdom hi hJμ ?_
  simp only [Y,add_sub_cancel_right]
  rw [← hJmap]
  exact hSub

end
end ColdStartV13.ActualShiftedPlane
