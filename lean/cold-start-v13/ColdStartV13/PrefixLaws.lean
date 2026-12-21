import ColdStartV13.PrefixCoordinates
import ColdStartV13.GaussianFiberTails
import Mathlib.MeasureTheory.Integral.Prod

/-! # Exact smooth Gaussian-tailed prefix data on Fin-coordinate spaces -/
namespace ColdStartV13.PrefixLaws

open MeasureTheory ProbabilityTheory Set Function
open ColdStartV13.PrefixCoordinates ColdStartV13.ConditionalDensity
open ColdStartV13.ConditionalQuantileLift ColdStartV13.ParametricQuantile
open ColdStartV13.GaussianFiberTails
open scoped ENNReal ProbabilityTheory

noncomputable section

theorem gaussian_jet_comp_isometry {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F ≃ₗᵢ[ℝ] E) {p : E → ℝ} (hp : GaussianJetBound p) :
    GaussianJetBound (fun x => p (L x)) := by
  obtain ⟨hC,hpos,C,c,hC',hc',hB⟩ := hp
  have hComp : ContDiff ℝ 1 (fun x => p (L x)) :=
    hC.comp L.toContinuousLinearEquiv.contDiff
  refine ⟨hComp,fun x => hpos (L x),C,c,hC',hc',?_⟩
  intro x
  have h := ((hC.differentiable_one (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => p (L y)) x = _ at h
  rw [h,← L.norm_map x]
  apply max_le
  · exact (le_max_left _ _).trans (hB (L x))
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hL : ‖(L : F →L[ℝ] E)‖ ≤ 1 := L.toLinearIsometry.norm_toContinuousLinearMap_le
    exact (mul_le_of_le_one_right (norm_nonneg _) hL).trans ((le_max_right _ _).trans (hB (L x)))

def splitDensity {n : ℕ} (p : Vec (n+1) → ℝ) (z : Vec n × ℝ) : ℝ :=
  p ((splitLast n).symm z)

def prefixDensity {n : ℕ} (p : Vec (n+1) → ℝ) : Vec n → ℝ :=
  prefixMass (splitDensity p)

def fiberDensity {n : ℕ} (p : Vec (n+1) → ℝ) : Vec n → ℝ → ℝ :=
  conditionalDensity (splitDensity p)

theorem split_density_preserves {n : ℕ} {p : Vec (n+1) → ℝ}
    (h : GaussianJetBound p) (hi : Integrable p volume) :
    GaussianJetBound (splitDensity p) ∧ Integrable (splitDensity p) volume ∧
      (∫ x, splitDensity p x ∂volume) = ∫ x, p x ∂volume := by
  have h1 := gaussian_jet_comp_isometry (splitLast n).symm h
  let L := splitHomeo n
  have hM := (split_measurePreserving n).symm L.toMeasurableEquiv
  have hp : Continuous p := h.1.continuous
  exact ⟨h1,(hM.integrable_comp hp.aestronglyMeasurable).mpr hi,
    hM.integral_comp L.toMeasurableEquiv.symm.measurableEmbedding p⟩

theorem split_density_fibers {n : ℕ} {p : Vec (n+1) → ℝ}
    (h : GaussianJetBound (splitDensity p)) :
    ∀ x : Vec n, Integrable (fun y : ℝ => splitDensity p (x,y)) volume := by
  obtain ⟨hA,_,C,c,hC,hc,hBd⟩ := h
  intro x
  have h₀ : Integrable (fun y : ℝ => Real.exp (-(c/2)*y^2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  refine (h₀.const_mul (C*Real.exp (-(c/2)*‖x‖^2))).mono'
    (hA.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun y => (le_max_left _ _).trans (split_gaussian_bound hC hc hBd x y)

/-- One complete density-decomposition step of the Fin-prefix induction. -/
theorem prefix_law_step {n : ℕ} {p : Vec (n+1) → ℝ}
    (h : GaussianJetBound p) (hi : Integrable p volume) :
    GaussianJetBound (prefixDensity p) ∧
    Integrable (prefixDensity p) volume ∧
    (∫ x, prefixDensity p x ∂volume) = (∫ x, p x ∂volume) ∧
    PositiveFiber (fiberDensity p) ∧ Measurable (uncurry (fiberDensity p)) ∧
    ContDiff ℝ 1 (cum (fiberDensity p)) ∧
    (law p).map (splitHomeo n) = law (prefixDensity p) ⊗ₘ densityKernel (fiberDensity p) := by
  obtain ⟨hS,hI,hM⟩ := split_density_preserves h hi
  have hC : Continuous (splitDensity p) := hS.1.continuous
  have hP : ∀ x, 0 < splitDensity p x := hS.2.1
  have hfib := split_density_fibers hS
  have hfc (x : Vec n) : Continuous (fun y => splitDensity p (x,y)) :=
    hC.comp (continuous_const.prodMk continuous_id)
  have ⟨hprefix,hcdf⟩ := gaussian_prefix_and_cdf hS
  have hid : Integrable (splitDensity p) ((volume : Measure (Vec n)).prod volume) := by
    rw [← Measure.volume_eq_prod (Vec n) ℝ]
    exact hI
  have hiP : Integrable (prefixDensity p) volume := hid.integral_prod_left
  have hMp : (∫ x, prefixDensity p x ∂volume) = (∫ x, p x ∂volume) := by
    change (∫ x, ∫ y : ℝ, splitDensity p (x,y) ∂volume ∂volume) = _
    rw [← integral_prod _ hid,← Measure.volume_eq_prod (Vec n) ℝ,hM]
  refine ⟨hprefix,hiP,hMp,conditionalDensity_fiber hfc hfib hP,
    conditionalDensity_measurable hC.measurable,hcdf,?_⟩
  have hMap := map_weighted_of_preserving (splitHomeo n).toMeasurableEquiv
    (split_measurePreserving n) (ENNReal.measurable_ofReal.comp h.1.continuous.measurable)
  change (law p).map (splitHomeo n) =
    (volume : Measure (Vec n × ℝ)).withDensity (fun x => ENNReal.ofReal (splitDensity p x)) at hMap
  rw [hMap,Measure.volume_eq_prod (Vec n) ℝ,
    product_density_eq_compProd (volume : Measure (Vec n)) hC.measurable hfc hfib hP]
  rfl

end
end ColdStartV13.PrefixLaws
