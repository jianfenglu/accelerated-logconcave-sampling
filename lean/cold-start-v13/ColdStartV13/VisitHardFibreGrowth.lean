import ColdStartV13.VisitHardCorrectionWindow
import ColdStartV13.VisitHardPolynomialInputs
import ColdStartV13.VisitAdjointDensityMoment
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

namespace ColdStartV13.VisitHardFibreGrowth
open MeasureTheory ProbabilityTheory Set Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.OUGradientBudget ColdStartV13.VisitHardCorrectionWindow
open ColdStartV13.VisitHardPolynomialInputs ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ComparisonMomentStep
open scoped RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

/-- Only the genuine high joint density needs a Gaussian envelope.
Every lower conditional observed row has a finite exponential-square
moment for almost every retained x, simultaneously for all OU times. -/
theorem observed_fibre_moments (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X)
    [IsMarkovKernel κ] (h : HasMoment (ν ⊗ₘ κ)) :
    ∀ᵐ x ∂ν, ∀ t : ℝ, HasMoment (((κ x).prod Γ).map (observedPair t)) := by
  obtain ⟨a,ha,hI⟩ := h
  have hi := (Measure.integrable_compProd_iff hI.aestronglyMeasurable).1 hI
  filter_upwards [hi.1] with x hx
  have hm : HasMoment (κ x) := by
    refine ⟨a,ha,hx.mono' (show AEStronglyMeasurable (fun o : X => exp (a*‖o‖^2)) (κ x) from
      (by fun_prop : Measurable _).aestronglyMeasurable) (ae_of_all _ fun o => ?_)⟩
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ‖x‖ ‖o‖) 2) ha.le)
  intro t
  let T : S→L[ℝ]X := exp (-t) • ((fst ℝ X X) + √(OUIntegratedMark.clock t) • (snd ℝ X X))
  change HasMoment (((κ x).prod Γ).map (fun z => T z))
  apply map_of_linear_growth T.continuous.measurable (prod_hasMoment hm std_hasMoment) (C:=‖T‖)
  intro z
  exact (T.le_opNorm z).trans (mul_le_mul_of_nonneg_left (by linarith : ‖z‖ ≤ 1+‖z‖) (norm_nonneg _))

variable [DecidableEq I]
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
omit [DecidableEq I] in
theorem normsq_poly_int (ρ : Measure X) (h : HasMoment ρ) (F : X→Z) (hc : Continuous F) (hg : Poly F) :
    Integrable (fun x => ‖F x‖^2) ρ := by
  have g := poly_bilinear (innerSL ℝ (E:=Z)) hg hg
  obtain ⟨C,_,n,hC⟩ := g
  simp_rw [←real_inner_self_eq_norm_sq]
  exact PolynomialMoment.integrable_of_growth h (hc.inner hc).stronglyMeasurable.aestronglyMeasurable n (ae_of_all _ hC)

theorem fibre_test_integrable (ρ : Measure X) (h : HasMoment ρ) (F : X→Z)
    (hf : C1Poly F) : Integrable (fun z => ‖F z‖^2) ρ ∧ Integrable (jac F) ρ := by
  refine ⟨normsq_poly_int ρ h F hf.1.continuous hf.2.1,?_⟩
  unfold jac
  apply integrable_finsetSum
  intro j _
  let E := (ContinuousLinearMap.apply ℝ Z (basisDir j))
  exact normsq_poly_int ρ h _ (E.continuous.comp (hf.1.continuous_fderiv one_ne_zero)) (poly_linear E hf.2.2)

omit [DecidableEq I] in
theorem fibre_Q_diagonal (ρ : Measure X) (h : HasMoment ρ) (Q : X→X→L[ℝ]X)
    (hQ : Continuous Q) (hQp : Poly Q) (F : X→X) (hf : C1Poly F) :
    Integrable (fun o => ⟪F o,Q o (F o)⟫_ℝ) ρ := by
  have hP := poly_bilinear (innerSL ℝ (E:=X)) hf.2.1
    (poly_bilinear (ContinuousLinearMap.id ℝ (X→L[ℝ]X)) hQp hf.2.1)
  obtain ⟨C,_,n,hC⟩ := hP
  exact PolynomialMoment.integrable_of_growth h (hf.1.continuous.inner
    (hQ.clm_apply hf.1.continuous)).stronglyMeasurable.aestronglyMeasurable n (ae_of_all _ hC)

end
end ColdStartV13.VisitHardFibreGrowth
#print axioms ColdStartV13.VisitHardFibreGrowth.observed_fibre_moments
#print axioms ColdStartV13.VisitHardFibreGrowth.fibre_test_integrable
#print axioms ColdStartV13.VisitHardFibreGrowth.fibre_Q_diagonal
