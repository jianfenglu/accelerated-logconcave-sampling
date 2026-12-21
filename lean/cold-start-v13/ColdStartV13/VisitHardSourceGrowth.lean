import ColdStartV13.VisitHardFibreGrowth
import ColdStartV13.VisitHardProjectedFubini

namespace ColdStartV13.VisitHardSourceGrowth
open MeasureTheory ProbabilityTheory Set Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.OUGradientBudget ColdStartV13.VisitHardCorrectionWindow
open ColdStartV13.VisitHardPolynomialInputs ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitHardFibreGrowth ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitPositionMixedScore ColdStartV13.VisitMomentumClock
open scoped RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
omit [DecidableEq I] [NormedSpace ℝ Z] in
theorem poly_section (F : S→Z) (x : X) (hf : Poly F) : Poly (fun o => F (x,o)) := by
  obtain ⟨C,hC,n,h⟩ := hf
  refine ⟨C*(1+‖x‖)^n,by positivity,n,fun o => ?_⟩
  have hq : 1+‖(x,o)‖ ≤ (1+‖x‖)*(1+‖o‖) := by
    rw [Prod.norm_def,add_mul,one_mul,mul_add,mul_one]
    rcases le_total ‖x‖ ‖o‖ with h|h
    · rw [max_eq_right h]; nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg x) (norm_nonneg o)]
    · rw [max_eq_left h]; nlinarith [norm_nonneg o, mul_nonneg (norm_nonneg x) (norm_nonneg o)]
  exact (h _).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq n) hC).trans_eq
    (by rw [mul_pow]; ring))

omit [DecidableEq I] in
theorem c1poly_section (F : S→Z) (x : X) (hf : C1Poly F) : C1Poly (fun o => F (x,o)) := by
  let R := VisitRelativeScoreSlots.right (P:=X) (M:=X)
  let T := (compL ℝ X S Z).flip R
  have hI (o : X) : HasFDerivAt (fun o : X => (x,o)) R o :=
    (hasFDerivAt_const x o).prodMk (hasFDerivAt_id o)
  have hd : fderiv ℝ (fun o => F (x,o)) = fun o => T (fderiv ℝ F (x,o)) := funext fun o =>
    ((hf.1.differentiable_one (x,o)).hasFDerivAt.comp o (hI o)).fderiv
  refine ⟨hf.1.comp (contDiff_const.prodMk contDiff_id),poly_section _ _ hf.2.1,?_⟩
  rw [hd]
  exact poly_linear T (poly_section _ _ hf.2.2)

/-- Per-fibre Bochner tests from the manuscript's primitive polynomial jets;
nothing asserts that a Q-diagonal or a differentiated projected field is integrable. -/
theorem true_fibre_inputs (ρ : Measure X) (hρ : HasMoment ρ) (L : S→ℝ) (x : X)
    (N : Y→L[ℝ]X) (f : S→Y) (hf : C1Poly f) (hu : C1Poly (posScore L))
    (hw : ContDiff ℝ 2 (momScore L)) (hwp : Poly (fderiv ℝ (momScore L))) :
    let F := fun o => f (x,o)
    let U := fun o => posScore L (x,o)
    let Q := fun o => momentumBlock (momScore L) (x,o)
    Integrable (fun o => ‖F o‖^2) ρ ∧ Integrable (jac F) ρ ∧
      ∀ T∈({fun o => N (F o),U} : Set (X→X)),
        Integrable (fun o => ⟪T o,Q o (T o)⟫_ℝ) ρ ∧
        Integrable (fun o => ‖T o‖^2) ρ ∧ Integrable (jac T) ρ := by
  intro F U Q
  have hF := c1poly_section f x hf
  have hU := c1poly_section (posScore L) x hu
  have hN := c1poly_linear N hF
  have hQp : Poly Q := poly_section _ x (poly_linear (momentumSlot (I:=I)) hwp)
  have hQc : Continuous Q := ((momentumSlot (I:=I)).continuous.comp
    (hw.continuous_fderiv (by norm_num))).comp (continuous_const.prodMk continuous_id)
  obtain ⟨hi,hj⟩ := fibre_test_integrable ρ hρ F hF
  refine ⟨hi,hj,fun T hT => ?_⟩
  have ht : C1Poly T := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hT
    rcases hT with rfl|rfl
    · exact hN
    · exact hU
  exact ⟨fibre_Q_diagonal ρ hρ Q hQc hQp T ht,fibre_test_integrable ρ hρ T ht⟩

omit [DecidableEq I] in
/-- The non-absolute scalar mixed product also lies in L¹ on each actual
lower slice, without invoking a signed bound or a Fubini premise. -/
theorem true_cross_integrable (ρ : Measure X) (hρ : HasMoment ρ) (L : S→ℝ) (x : X)
    (N : Y→L[ℝ]X) (f : S→Y) (hf : C1Poly f) (hu : C1Poly (posScore L))
    (hw : ContDiff ℝ 2 (momScore L)) (hwp : Poly (fderiv ℝ (momScore L))) :
    Integrable (fun o => ⟪N (f (x,o)),momentumBlock (momScore L) (x,o) (posScore L (x,o))⟫_ℝ) ρ := by
  let Q := fun o => momentumBlock (momScore L) (x,o)
  let U := fun o => posScore L (x,o)
  let F := fun o => N (f (x,o))
  have hF : C1Poly F := c1poly_linear N (c1poly_section f x hf)
  have hU : C1Poly U := c1poly_section _ x hu
  have hQp : Poly Q := poly_section _ x (poly_linear (momentumSlot (I:=I)) hwp)
  have hQc : Continuous Q := ((momentumSlot (I:=I)).continuous.comp
    (hw.continuous_fderiv (by norm_num))).comp (continuous_const.prodMk continuous_id)
  have hP := poly_bilinear (innerSL ℝ (E:=X)) hF.2.1
    (poly_bilinear (ContinuousLinearMap.id ℝ (X→L[ℝ]X)) hQp hU.2.1)
  obtain ⟨C,_,n,hC⟩ := hP
  exact PolynomialMoment.integrable_of_growth hρ (hF.1.continuous.inner
    (hQc.clm_apply hU.1.continuous)).stronglyMeasurable.aestronglyMeasurable n (ae_of_all _ hC)

omit [DecidableEq I] in
theorem simultaneous_lower_moments (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X)
    [IsMarkovKernel κ] (c a v : ℝ) (ρ : ℝ→X→Measure X) (h : HasMoment (ν ⊗ₘ κ))
    (hLo : ∀ p ∈ Icc a (a+1), ∀ x, ρ p x = ((κ x).prod Γ).map (observedPair (ouPrecisionClock c v p))) :
    ∀ᵐ s : ℝ×X ∂((volume : Measure ℝ).restrict (Icc a (a+1))).prod ν, HasMoment (ρ s.1 s.2) := by
  let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
  have hh := observed_fibre_moments ν κ h
  have hh' := (Measure.quasiMeasurePreserving_snd (μ:=ζ) (ν:=ν)).ae hh
  have hp := (Measure.quasiMeasurePreserving_fst (μ:=ζ) (ν:=ν)).ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hh',hp] with s hx hs
  rw [hLo _ hs]
  exact hx _

end
end ColdStartV13.VisitHardSourceGrowth
#print axioms ColdStartV13.VisitHardSourceGrowth.true_fibre_inputs
#print axioms ColdStartV13.VisitHardSourceGrowth.simultaneous_lower_moments
