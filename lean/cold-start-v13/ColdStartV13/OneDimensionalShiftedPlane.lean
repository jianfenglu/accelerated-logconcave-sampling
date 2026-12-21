import ColdStartV13.OneDimensionalGaussianSubgradient

/-! # Shifted supporting plane on the actual real Gaussian posterior laws
This final 1D theorem has no entropy-subgradient or transport premise.
It does not assert the still separate arbitrary-dimensional existence. -/
namespace ColdStartV13.OneDimensionalShiftedPlane

open MeasureTheory InformationTheory ProbabilityTheory Set Filter InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.HeatEquation
open ColdStartV13.ShiftedPosteriorEntropy ColdStartV13.ShiftedPlaneAlgebra ColdStartV13.ShiftedPlane
open ColdStartV13.OneDimensionalGaussianSubgradient
open scoped ENNReal RealInnerProductSpace

noncomputable section

theorem shifted_plane_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V : ℝ → ℝ} (hU : Differentiable ℝ U) (hV : Continuous V)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    {v ξ : ℝ} (hv : 0 < v) (hξ : 0 < ξ) (hwindow : 2*ξ*v ≤ 1) (z w : ℝ)
    (hUμ : Integrable (basePosterior U v z) (gibbs (basePosterior U v z)))
    (hVν : Integrable (shiftedPosterior V v z w) (gibbs (shiftedPosterior V v z w)))
    (hWμ : Integrable (quadratic v z) (gibbs (basePosterior U v z)))
    (hWν : Integrable (quadratic v z) (gibbs (shiftedPosterior V v z w)))
    (hX2 : MemLp (id : ℝ → ℝ) 2 (gibbs (basePosterior U v z)))
    (hY2 : MemLp (id : ℝ → ℝ) 2 (gibbs (shiftedPosterior V v z w)))
    (hScore : MemLp (deriv (basePosterior U v z)) 2 (gibbs (basePosterior U v z)))
    (hPriorScore : MemLp (gradient U) 2 (gibbs (basePosterior U v z)))
    {X G : Ω → ℝ} (hX : Measurable X)
    (hL : μ.map X = posterior (gibbs U) v z)
    (hdom : ∀ᵐ ω ∂μ, finiteConjugate V (G ω))
    (hi : Integrable (fun ω => conclusionIntegrand U V ξ v (X ω) (G ω) w) μ) :
    (∫ ω, conclusionIntegrand U V ξ v (X ω) (G ω) w ∂μ) ≤
      Real.log (density (gibbs U) v z / density (gibbs V) v (z+w)) := by
  obtain ⟨T,hMap,hSub⟩ := shifted_posterior_subgradient_real hU hV hIU hIV hv z w
    hUμ hVν hWμ hWν hX2 hY2 hScore
  let P := gibbs (basePosterior U v z)
  let Q := gibbs (shiftedPosterior V v z w)
  have hXP : μ.map X = P := hL.trans (actual_base_posterior hIU hv z)
  have hTP : P.map T = Q := hMap
  let Y := fun ω => T (X ω)+w
  let addW : ℝ → ℝ := fun x => x+w
  let subW : ℝ → ℝ := fun x => x-w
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
  have hT2 : MemLp (T : ℝ → ℝ) 2 P :=
    (show MemLp (id : ℝ → ℝ) 2 (P.map T) by rwa [hTP]).comp_of_map T.measurable.aemeasurable
  have hE : MemLp (fun x => T x-x) 2 P := hT2.sub hX2
  have hJ : Integrable (fun x => subgradientCost U v x (T x-x)) P := by
    simp only [subgradientCost,Real.inner_apply,Real.norm_eq_abs,sq_abs]
    exact ((hPriorScore.integrable_mul hE).neg).add (hE.integrable_sq.div_const _)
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
end ColdStartV13.OneDimensionalShiftedPlane
