import ColdStartV13.V0808MixedT4RawPosteriorFourth
import ColdStartV13.VisitPhysicalMomentumMatrix
import ColdStartV13.VisitMatrixCoordinates

/-! Uniform fourth price for the original *unaveraged* physical
matrix. The bound is uniform in the conditional latent law, not
inferred from the averaged spectral tail. -/
namespace ColdStartV13.V0808MixedT4RawMatrixFourth
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped MeasureTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitGaussianFibreClock (fibreQ fibreQ_measurable mat_norm_le_abs_sum)
open ColdStartV13.VisitParametricGaussianHessian (gainPrior parametricHessian_eq)
open ColdStartV13.VisitMomentumRegression (scaledPrior physicalMomentumLaw physicalNoiseVariance absoluteGain)
open ColdStartV13.VisitPhysicalMomentumMatrix (physicalStd absoluteGain_measurable physicalStd_measurable)
open ColdStartV13.VisitMatrixCoordinates (toOperator)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open ColdStartV13.V0808MixedT4RawPosteriorFourth (posteriorEnergy posterior_energy relative_entry_dom)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Mat" => EuclideanSpace ℝ (Fin d×Fin d)
local notation "Op" => X→L[ℝ]X

private theorem quartic_point {x j b : ℝ} (hx : 0≤x) (_hj : 0≤j) (hb : 0≤b)
    (h : x≤b*(1+j)) : x^4≤(2*b)^4*(1+j^4) := by
  by_cases h₁ : j≤1
  · have h₂ : x≤2*b := h.trans (by nlinarith only [mul_nonneg hb (sub_nonneg.mpr h₁)])
    exact (pow_le_pow_left₀ hx h₂ _).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity)))
  · have h₂ : x≤(2*b)*j := h.trans (by
      nlinarith only [mul_nonneg hb (sub_nonneg.mpr (le_of_not_ge h₁))])
    calc
      x^4 ≤ ((2*b)*j)^4 := pow_le_pow_left₀ hx h₂ _
      _ = (2*b)^4*j^4 := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

def rawBlock (μ : Measure X) (c p : ℝ) (y : X) : Op :=
  toOperator (fibreQ μ (absoluteGain c) (physicalStd c) (p,y))

def cost (d : ℕ) (C : ℝ) : ℝ :=
  (2*(‖toOperator (I:=Fin d)‖*(d:ℝ)^2*(1+C)))^4 *
    (1+∫ g : Space d,‖g‖^8 ∂stdGaussian (Space d))

theorem fibre (μ : Measure X) [IsProbabilityMeasure μ] {c p C : ℝ}
    (hN : 0<physicalNoiseVariance c p) (hC : (physicalNoiseVariance c p)⁻¹≤C) :
    let h := fun y=>‖rawBlock μ c p y‖^4
    Integrable h (physicalMomentumLaw μ c p) ∧
      (∫ y,h y ∂physicalMomentumLaw μ c p)≤cost d C := by
  intro h
  let n := physicalNoiseVariance c p
  let ν := scaledPrior μ c p
  let m := heatLaw ν n
  let J := posteriorEnergy ν n
  let M := fun y : X=>fibreQ μ (absoluteGain c) (physicalStd c) (p,y)
  let B := ‖toOperator (I:=Fin d)‖*(d:ℝ)^2*(1+C)
  let g := fun y : X=>(2*B)^4*(1+J y^4)
  have hmν : Measurable (fun x : X=>absoluteGain c p • x) := by fun_prop
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmν.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure m := isProbabilityMeasure_heatLaw ν n
  have hC₀ : 0≤C := (inv_nonneg.mpr hN.le).trans hC
  have hJ₀ (y : X) : 0≤J y := integral_nonneg (fun _=>div_nonneg (sq_nonneg _) hN.le)
  have hJ := posterior_energy ν hN
  have hM : Measurable M :=
    (fibreQ_measurable μ (absoluteGain_measurable c) (physicalStd_measurable c)).comp
      (measurable_const.prodMk measurable_id)
  have hEntry (y : X) (ij : Fin d×Fin d) : |M y ij|≤1+C+C*J y := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    change |inner ℝ (b ij.1) (b ij.2)-VisitParametricGaussianHessian.parametricHessian
      μ (absoluteGain c) (physicalStd c) (b ij.1) (b ij.2) (p,y)|≤_
    have hs : 0<physicalStd c p :=
      (show 0<Real.sqrt n from Real.sqrt_pos.mpr (show 0<n from hN))
    rw [parametricHessian_eq μ (absoluteGain c) (physicalStd c) (b ij.1) (b ij.2) p y hs]
    exact relative_entry_dom ν hN hC y (b ij.1) (b ij.2)
      (b.orthonormal.norm_eq_one _) (b.orthonormal.norm_eq_one _)
  have hMat (y : X) : ‖M y‖≤(d:ℝ)^2*(1+C+C*J y) := by
    calc
      ‖M y‖ ≤ ∑ ij : Fin d×Fin d,|M y ij| := mat_norm_le_abs_sum _
      _ ≤ ∑ _ : Fin d×Fin d,(1+C+C*J y) :=
        Finset.sum_le_sum (fun ij : Fin d×Fin d => fun _=>hEntry y ij)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,
          Fintype.card_fin,Nat.cast_mul,nsmul_eq_mul,pow_two]
  have hD (y : X) : h y≤g y := by
    change ‖toOperator (M y)‖^4≤_
    apply quartic_point (norm_nonneg _) (hJ₀ y) (by unfold B; positivity)
    calc
      ‖toOperator (M y)‖ ≤ ‖toOperator (I:=Fin d)‖*‖M y‖ := (toOperator (I:=Fin d)).le_opNorm _
      _ ≤ ‖toOperator (I:=Fin d)‖*((d:ℝ)^2*(1+C+C*J y)) :=
        mul_le_mul_of_nonneg_left (hMat y) (norm_nonneg (toOperator (I:=Fin d)))
      _ = (‖toOperator (I:=Fin d)‖*(d:ℝ)^2)*(1+C+C*J y) := by ring
      _ ≤ (‖toOperator (I:=Fin d)‖*(d:ℝ)^2)*((1+C)*(1+J y)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hJ₀ y]) (by positivity)
      _ = B*(1+J y) := by unfold B; ring
  have hg : Integrable g m := ((integrable_const 1).add hJ.1).const_mul _
  have hIm : AEStronglyMeasurable h m :=
    (((toOperator (I:=Fin d)).continuous.measurable.comp hM).norm.pow_const 4).aestronglyMeasurable
  have hI : Integrable h m := hg.mono' hIm (ae_of_all _ (fun y=>by
    rw [Real.norm_of_nonneg (by unfold h; positivity)]
    exact hD y))
  change Integrable h m ∧ (∫ y,h y ∂m)≤_
  refine ⟨hI,(integral_mono hI hg hD).trans ?_⟩
  unfold g cost
  rw [integral_const_mul,integral_add (integrable_const 1) hJ.1,integral_const,probReal_univ,one_smul]
  have hBill : (1+∫ y,J y^4 ∂m)≤1+∫ g : X,‖g‖^8 ∂stdGaussian X :=
    add_le_add (le_refl (1:ℝ)) hJ.2
  exact mul_le_mul_of_nonneg_left hBill (by positivity)

end
end ColdStartV13.V0808MixedT4RawMatrixFourth
#assert_standard_axioms ColdStartV13.V0808MixedT4RawMatrixFourth.fibre
