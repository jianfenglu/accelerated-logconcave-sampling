import ColdStartV13.PosteriorGaussianJets
import ColdStartV13.PositiveDerivativeIBP

/-! # Actual multidimensional Gaussian-posterior entropy subgradient
The verified Knothe construction replaces the cited arbitrary optimal
transport subgradient theorem. No transport existence or analytic
subgradient premise is used. -/
namespace ColdStartV13.ActualGaussianSubgradient

open MeasureTheory InformationTheory ProbabilityTheory Set Filter InnerProductSpace Function
open ColdStartV13.GibbsCurvature ColdStartV13.ShiftedPosteriorEntropy
open ColdStartV13.GaussianFiberTails ColdStartV13.KnotheEuclidean
open ColdStartV13.EntropyJacobian ColdStartV13.PositiveDerivativeIBP
open ColdStartV13.TriangularEntropySubgradient ColdStartV13.PosteriorGaussianJets
open ColdStartV13.ShiftedPosteriorTransport ColdStartV13.ShiftedPlane
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normalized_density_mass {U : E → ℝ} (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) :
    ∫ x, normalizedDensity U x ∂volume = 1 := by
  unfold normalizedDensity
  rw [integral_div]
  exact div_self (partition_pos hU hIU).ne'

theorem base_posterior_position_memLp {U : E → ℝ}
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {v : ℝ} (hv : 0 < v) (z : E) :
    MemLp (id : E → E) 2 (gibbs (basePosterior U v z)) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  have h := (PosteriorMoments.position_memLp (gibbs U) (Real.sqrt_pos.mpr hv) z).2
  rw [HeatPosteriorUpper.posterior_eq_gibbs_potential U hIU hv z] at h
  exact h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem quadratic_integrable_of_position {μ : Measure E} [IsProbabilityMeasure μ]
    (h : MemLp (id : E → E) 2 μ) (v : ℝ) (z : E) :
    Integrable (quadratic v z) μ := by
  have hh := h.sub (memLp_const z)
  exact ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh).const_mul _

omit [BorelSpace E] in
theorem prior_score_memLp_of_posterior {U : E → ℝ} {μ : Measure E}
    [IsProbabilityMeasure μ] (hU : Differentiable ℝ U)
    (hPos : MemLp (id : E → E) 2 μ) (v : ℝ) (z : E)
    (hPost : MemLp (gradient (basePosterior U v z)) 2 μ) :
    MemLp (gradient U) 2 μ := by
  have hgrad : (fun x => gradient (basePosterior U v z) x-v⁻¹ • (x-z)) = gradient U := by
    funext x
    have h := ((hU x).hasFDerivAt.add (quadratic_derivative v z x)).fderiv
    change fderiv ℝ (basePosterior U v z) x = fderiv ℝ U x+v⁻¹ • innerSL ℝ (x-z) at h
    apply (toDual ℝ E).injective
    rw [map_sub,map_smul,toDual_gradient,toDual_gradient,h]
    change fderiv ℝ U x + v⁻¹ • innerSL ℝ (x-z) - v⁻¹ • innerSL ℝ (x-z) = _
    abel
  rw [← hgrad]
  exact hPost.sub ((hPos.sub (memLp_const z)).const_smul v⁻¹)

theorem actual_gaussian_subgradient {U V : E → ℝ}
    (hU : Differentiable ℝ U) (hV : Continuous V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hUJ : GaussianJetBound (normalizedDensity U))
    (hVJ : GaussianJetBound (normalizedDensity V))
    {v : ℝ} (hv : 0 < v) (z w : E)
    (hUμ : Integrable (basePosterior U v z) (gibbs (basePosterior U v z)))
    (hVν : Integrable (shiftedPosterior V v z w) (gibbs (shiftedPosterior V v z w)))
    (hFisher : MemLp (gradient (basePosterior U v z)) 2 (gibbs (basePosterior U v z))) :
    ∃ T : E ≃ᵐ E, (gibbs (basePosterior U v z)).map T =
      gibbs (shiftedPosterior V v z w) ∧
      Integrable (fun x => subgradientCost U v x (T x-x)) (gibbs (basePosterior U v z)) ∧
      (∫ x, subgradientCost U v x (T x-x) ∂gibbs (basePosterior U v z)) ≤
        (klDiv (gibbs (shiftedPosterior V v z w)) (gibbs (quadratic v z))).toReal -
        (klDiv (gibbs (basePosterior U v z)) (gibbs (quadratic v z))).toReal := by
  let A := basePosterior U v z
  let B := shiftedPosterior V v z w
  let μ := gibbs A
  let ν := gibbs B
  let V' := fun x => V (x+w)
  have hA : Differentiable ℝ A := fun x =>
    ((hU x).hasFDerivAt.add (quadratic_derivative v z x)).differentiableAt
  have hV' : Continuous V' := hV.comp (continuous_id.add continuous_const)
  have hB : Continuous B := hV'.add (quadratic_continuous v z)
  have hIV' : Integrable (fun x => Real.exp (-V' x)) (volume : Measure E) :=
    hIV.comp_add_right w
  have hAI : Integrable (fun x => Real.exp (-A x)) (volume : Measure E) :=
    basePosterior_integrable hU.continuous hIU hv z
  have hBI : Integrable (fun x => Real.exp (-B x)) (volume : Measure E) :=
    basePosterior_integrable hV' hIV' hv z
  let : IsProbabilityMeasure μ := gibbs_probability hAI
  let : IsProbabilityMeasure ν := gibbs_probability hBI
  have hpA : Integrable (normalizedDensity A) (volume : Measure E) := hAI.div_const _
  have hpB : Integrable (normalizedDensity B) (volume : Measure E) := hBI.div_const _
  have hζ := posterior_jet_bound hU.continuous hIU hUJ hv z
  have hη := shifted_posterior_jet_bound hV hIV hVJ hv z w
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨T₀,hTC,_,hMap,hTri,hPosDiag⟩ := triangular_transport_of_gaussian_jet b hζ hη
    hpA hpB (normalized_density_mass hA.continuous hAI) (normalized_density_mass hB hBI)
  let T := T₀.toMeasurableEquiv
  let T' := fderiv ℝ (T₀ : E → E)
  have hD (x : E) : HasFDerivAt T (T' x) x := (hTC.differentiable_one x).hasFDerivAt
  have hMap' : μ.map T = ν := by
    unfold μ ν
    rw [gibbs_eq_withDensity A,gibbs_eq_withDensity B]
    exact hMap
  have hX2 : MemLp (id : E → E) 2 μ := base_posterior_position_memLp hIU hv z
  have hY2 : MemLp (id : E → E) 2 ν := base_posterior_position_memLp hIV' hv z
  have hT2 : MemLp (T : E → E) 2 μ :=
    (show MemLp (id : E → E) 2 (μ.map T) by rwa [hMap']).comp_of_map T.measurable.aemeasurable
  have hE : MemLp (fun x => T x-x) 2 μ := hT2.sub hX2
  have hQA : Integrable (quadratic v z) μ := quadratic_integrable_of_position hX2 v z
  have hQB : Integrable (quadratic v z) ν := quadratic_integrable_of_position hY2 v z
  have hScore (i : Fin (Module.finrank ℝ E)) : MemLp (fun x => fderiv ℝ A x (b i)) 2 μ := by
    have he : (fun x => fderiv ℝ A x (b i)) = fun x => inner ℝ (b i) (gradient A x) := by
      funext x
      rw [← toDual_gradient, toDual_apply_apply,real_inner_comm]
    rw [he]
    exact hFisher.const_inner (b i)
  have hDInt (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x => diagDisplacement b (T' x) i) μ := by
    let f := fun x => inner ℝ (b i) (T x)
    have hf : ContDiff ℝ 1 f := contDiff_const.inner ℝ hTC
    have hd (x : E) : fderiv ℝ f x (b i) = inner ℝ (b i) (T' x (b i)) := by
      have h := ((innerSL ℝ (b i)).hasFDerivAt.comp x (hD x)).fderiv
      change fderiv ℝ f x = _ at h
      rw [h]
      rfl
    have hInt := directional_integrable_of_nonneg hA hAI hf (hScore i)
      (hT2.const_inner (b i)) (fun x => by rw [hd]; exact (hPosDiag x i).le)
    have he : (fun x => diagDisplacement b (T' x) i) = fun x => fderiv ℝ f x (b i)-1 :=
      funext fun x => by rw [hd]; rfl
    rw [he]
    exact hInt.sub (integrable_const 1)
  have hPrior : MemLp (gradient U) 2 μ := prior_score_memLp_of_posterior hU hX2 v z hFisher
  have hii : Integrable (fun x => inner ℝ (gradient U x) (T x-x)) μ := by
    refine (hPrior.norm.integrable_mul hE.norm).mono' (hPrior.aestronglyMeasurable.inner
      hE.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    exact abs_real_inner_le_norm _ _
  have hiCost : Integrable (fun x => subgradientCost U v x (T x-x)) μ :=
    hii.neg.add (((memLp_two_iff_integrable_sq_norm hE.aestronglyMeasurable).mp hE).div_const _)
  exact ⟨T,hMap',hiCost,shifted_posterior_subgradient_of_triangular_map b hU hV hIU hIV hv z w
    hUμ hVν hQA hQB T hD hMap' hTri hPosDiag hScore hE hDInt⟩

end
end ColdStartV13.ActualGaussianSubgradient
