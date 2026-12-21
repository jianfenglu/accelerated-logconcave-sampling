import ColdStartV13.TriangularEntropySubgradient
import ColdStartV13.ShiftedPlane

/-! # Triangular entropy bound for the exact shifted Gaussian posteriors -/
namespace ColdStartV13.ShiftedPosteriorTransport

open MeasureTheory InformationTheory ProbabilityTheory Set Filter InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.ShiftedPosteriorEntropy
open ColdStartV13.ShiftedPlane ColdStartV13.EntropyJacobian
open ColdStartV13.TriangularEntropySubgradient
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [LinearOrder ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem quadratic_derivative (v : ℝ) (z x : E) :
    HasFDerivAt (quadratic v z) (v⁻¹ • innerSL ℝ (x-z)) x := by
  have h := ((hasFDerivAt_id x).sub_const z).norm_sq
  have h' := h.const_mul (v⁻¹/2)
  change HasFDerivAt (quadratic v z) _ x at h'
  convert h' using 1
  ext y
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,id_eq]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem quadratic_shift (U : E → ℝ) (hU : Differentiable ℝ U)
    {v : ℝ} (hv : 0 < v) (z x y : E) :
    quadratic v z y - quadratic v z x -
      fderiv ℝ (basePosterior U v z) x (y-x) = subgradientCost U v x (y-x) := by
  have h := ((hU x).hasFDerivAt.add (quadratic_derivative v z x)).fderiv
  change fderiv ℝ (basePosterior U v z) x =
    fderiv ℝ U x+v⁻¹ • innerSL ℝ (x-z) at h
  rw [h,← toDual_gradient (f:=U),add_apply,smul_apply,
    innerSL_apply_apply,smul_eq_mul]
  change quadratic v z y-quadratic v z x -
    (inner ℝ (gradient U x) (y-x)+v⁻¹*inner ℝ (x-z) (y-x)) =
      subgradientCost U v x (y-x)
  unfold quadratic subgradientCost
  conv_lhs => rw [show y-z=(x-z)+(y-x) by abel,norm_add_sq_real]
  field_simp [hv.ne']
  ring

/-- The exact common-Gaussian-carrier entropy subgradient for the translated
posterior pair. The cost remains an integral under the original posterior,
without replacing the shift or changing the Riesz score convention. -/
theorem shifted_posterior_subgradient_of_triangular_map
    (b : OrthonormalBasis ι ℝ E)
    {U V : E → ℝ} (hU : Differentiable ℝ U) (hV : Continuous V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {v : ℝ} (hv : 0 < v) (z w : E)
    (hUμ : Integrable (basePosterior U v z) (gibbs (basePosterior U v z)))
    (hVν : Integrable (shiftedPosterior V v z w) (gibbs (shiftedPosterior V v z w)))
    (hWμ : Integrable (quadratic v z) (gibbs (basePosterior U v z)))
    (hWν : Integrable (quadratic v z) (gibbs (shiftedPosterior V v z w)))
    (T : E ≃ᵐ E) {T' : E → E →L[ℝ] E}
    (hDiff : ∀ x, HasFDerivAt T (T' x) x)
    (hmap : (gibbs (basePosterior U v z)).map T = gibbs (shiftedPosterior V v z w))
    (hTri : ∀ x, (matrixOf b (T' x)).IsLowerTriangular)
    (hPos : ∀ x i, 0 < inner ℝ (b i) (T' x (b i)))
    (hScore : ∀ i, MemLp (fun x => fderiv ℝ (basePosterior U v z) x (b i)) 2
      (gibbs (basePosterior U v z)))
    (hE : MemLp (fun x => T x-x) 2 (gibbs (basePosterior U v z)))
    (hD : ∀ i, Integrable (fun x => diagDisplacement b (T' x) i)
      (gibbs (basePosterior U v z))) :
    (∫ x, subgradientCost U v x (T x-x) ∂gibbs (basePosterior U v z)) ≤
      (klDiv (gibbs (shiftedPosterior V v z w)) (gibbs (quadratic v z))).toReal -
      (klDiv (gibbs (basePosterior U v z)) (gibbs (quadratic v z))).toReal := by
  have hU' : Differentiable ℝ (basePosterior U v z) := fun x =>
    ((hU x).hasFDerivAt.add (quadratic_derivative v z x)).differentiableAt
  have hVw : Continuous (fun x => V (x+w)) := hV.comp (continuous_id.add continuous_const)
  have hV' : Continuous (shiftedPosterior V v z w) := hVw.add (quadratic_continuous v z)
  have h := triangular_entropy_subgradient b hU' hV' (quadratic_continuous v z)
    (basePosterior_integrable hU.continuous hIU hv z)
    (basePosterior_integrable hVw (hIV.comp_add_right w) hv z) (quadratic_integrable hv z)
    hUμ hVν hWμ hWν T hDiff hmap hTri hPos hScore hE hD
  simpa only [quadratic_shift U hU hv z] using h

end
end ColdStartV13.ShiftedPosteriorTransport
