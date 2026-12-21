import ColdStartV13.VisitHardGainSections
import ColdStartV13.VisitHardSourceGrowth
import ColdStartV13.VisitHardGibbsForm

namespace ColdStartV13.VisitHardRectangularForm
open MeasureTheory ProbabilityTheory Set Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitHardSourceWindow ColdStartV13.VisitHardSourceGrowth
open ColdStartV13.VisitHardCorrectionWindow ColdStartV13.VisitHardCorrection
open ColdStartV13.VisitHardGibbsForm ColdStartV13.VisitHardFibreGrowth
open ColdStartV13.VisitHardPolynomialInputs ColdStartV13.VisitHardGainSections
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitMomentumSemigroup ColdStartV13.VisitSelectedMomentumQ
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.VisitInterpolatedMomentumLaw
open ColdStartV13.VisitInterpolatedSelectedOperator ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.ExponentialSquareMoment
open scoped RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 360000
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => (X×X)

/-- The rows of an arbitrary rectangular matrix, and its exact HS and momentum
Dirichlet energies. The EQ(form) right hand side is a single expectation. -/
def RectForm (ρ : Measure X) (Q : X→X→L[ℝ]X) (R : K→X→X) : Prop :=
  (∫ o, ∑ k, ⟪R k o,Q o (R k o)⟫_ℝ ∂ρ) ≤
  ∫ o, ((∑ k, ‖R k o‖^2) + ∑ k, jac (R k) o) ∂ρ

theorem section_rectangular_form (ρ : Measure X) (p : ℝ) (Q : X→X→L[ℝ]X) (sc : GibbsSection ρ Q p)
    (R : K→X→X) (hR : ∀k,ContDiff ℝ 2 (R k))
    (hQ : ∀k,Integrable (fun o => ⟪R k o,Q o (R k o)⟫_ℝ) ρ)
    (hF : ∀k,Integrable (fun o => ‖R k o‖^2) ρ)
    (hD : ∀k,Integrable (jac (R k)) ρ) :
    (∀ o y, -(2*p)*‖y‖^2 ≤ ⟪y,Q o y⟫_ℝ) ∧ RectForm ρ Q R := by
  refine ⟨fun o y => ?_,?_⟩
  · rw [sc.q]; exact (sc.lower o y).trans_eq (q_uses_actual_hessian sc.W sc.smooth o y).symm
  · have b (k : K) : (∫ o, ⟪R k o,Q o (R k o)⟫_ℝ ∂ρ) ≤
        (∫ o, ‖R k o‖^2 ∂ρ) + (∫ o, jac (R k) o ∂ρ) := by
      have hh := gibbs_diag_price ρ sc.W sc.smooth sc.normInt sc.law (R k) (hR k)
      simp_rw [←sc.q] at hh
      exact hh (hQ k) (hF k) (hD k)
    unfold RectForm
    rw [integral_add (integrable_finsetSum _ (fun k _ => hF k))
      (integrable_finsetSum _ (fun k _ => hD k)),
      integral_finsetSum _ (fun k _ => hQ k),integral_finsetSum _ (fun k _ => hF k),
      integral_finsetSum _ (fun k _ => hD k), ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun k _ => b k)

theorem actual_rectangular_form (ρ : Measure X) (hρ : HasMoment ρ) (p : ℝ)
    (L : S→ℝ) (x : X) (hW : ContDiff ℝ 2 (momScore L)) (hwp : Poly (fderiv ℝ (momScore L)))
    (R : K→X→X) (hR : ∀k,ContDiff ℝ 2 (R k)) (hRP : ∀k,C1Poly (R k)) :
    let Q := fun o => momentumBlock (momScore L) (x,o)
    Nonempty (GibbsSection ρ Q p) →
    (∀ o y, -(2*p)*‖y‖^2 ≤ ⟪y,Q o y⟫_ℝ) ∧ RectForm ρ Q R := by
  rintro Q ⟨sc⟩
  have hQp : Poly Q := poly_section _ x (poly_linear (momentumSlot (I:=I)) hwp)
  have hQc : Continuous Q := ((momentumSlot (I:=I)).continuous.comp
    (hW.continuous_fderiv (by norm_num))).comp (continuous_const.prodMk continuous_id)
  exact section_rectangular_form ρ p Q sc R hR
    (fun k => fibre_Q_diagonal ρ hρ Q hQc hQp _ (hRP k))
    (fun k => (fibre_test_integrable ρ hρ _ (hRP k)).1) (fun k => (fibre_test_integrable ρ hρ _ (hRP k)).2)

theorem physical_rectangular_form {KRows : Type*} [Fintype KRows] (K : Kernel X X) [IsMarkovKernel K] (A : X→ℝ)
    {c p v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (hp : 10≤p) (hpv : p≤v) (x : X) (R : KRows→X→X) (hR : ∀j,ContDiff ℝ 2 (R j)) (hRP : ∀j,C1Poly (R j)) :
    let L := Function.uncurry (relativeJointLog K A (exp (-ouPrecisionClock c v p)*absoluteGain c v))
    let ρ := (physicalMomentumLaw (K x) c p)
    let Q := fun o => momentumBlock (momScore L) (x,o)
    ContDiff ℝ 2 L → ContDiff ℝ 2 (momScore L) → Poly (fderiv ℝ (momScore L)) → HasMoment ρ →
    (∀ o y, -(2*p)*‖y‖^2 ≤ ⟪y,Q o y⟫_ℝ) ∧ RectForm ρ Q R := by
  intro L ρ Q hL hw hwp hm
  exact actual_rectangular_form ρ hm p L x hw hwp R hR hRP
    (physical_gibbs_section K A hc hc' hp hpv x hL)

theorem interpolated_rectangular_form {KRows : Type*} [Fintype KRows] (K : Kernel X X) [IsMarkovKernel K] (A : X→ℝ)
    {k h p v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (hp : 10≤p) (hpv : p≤v) (hWin : h*(v+2)≤3/2) (x : X) (R : KRows→X→X) (hR : ∀j,ContDiff ℝ 2 (R j)) (hRP : ∀j,C1Poly (R j)) :
    let K' := normalizedKernel K k h
    let L := Function.uncurry (relativeJointLog K' A (exp (-ouPrecisionClock 0 v p)*scaledGain k h v))
    let ρ := (interpolatedLaw (K x) k h p)
    let Q := fun o => momentumBlock (momScore L) (x,o)
    ContDiff ℝ 2 L → ContDiff ℝ 2 (momScore L) → Poly (fderiv ℝ (momScore L)) → HasMoment ρ →
    (∀ o y, -(2*p)*‖y‖^2 ≤ ⟪y,Q o y⟫_ℝ) ∧ RectForm ρ Q R := by
  intro K' L ρ Q hL hw hwp hm
  exact actual_rectangular_form ρ hm p L x hw hwp R hR hRP
    (interpolated_gibbs_section K A hk hk' hh hh' hp hpv hWin x hL)

end
end ColdStartV13.VisitHardRectangularForm
#print axioms ColdStartV13.VisitHardRectangularForm.section_rectangular_form
#print axioms ColdStartV13.VisitHardRectangularForm.physical_rectangular_form
#print axioms ColdStartV13.VisitHardRectangularForm.interpolated_rectangular_form
