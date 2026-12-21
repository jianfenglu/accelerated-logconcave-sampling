import ColdStartV13.VisitHardRawDivergence
import ColdStartV13.VisitPrecisionSignSelection

namespace ColdStartV13.VisitHardAbsoluteRead
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitDerivativeBump ColdStartV13.VisitPrecisionSignSelection
open ColdStartV13.VisitHardRawDivergence
open scoped MeasureTheory ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

omit [DecidableEq I] in
theorem absolute_read_of_selected (μ : Measure S) [IsProbabilityMeasure μ] (hMom : HasMoment μ)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (T : ℝ→S→ℝ) (hT : Measurable (Function.uncurry T)) (n : ℕ) {C : ℝ} (hC : 0≤C)
    (hG : ∀p∈Icc a (a+1), ∀z, ‖T p z‖≤C*(1+‖z‖)^n) (B : ℝ) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let E := fun p => ∫ z, T p z ∂(retainedLower μ (ouPrecisionClock c v p))
    (∀χ : ℝ→ℝ, Measurable χ → (∀p,0≤χ p ∧ χ p≤1) → |∫p,E p ∂bumpLaw a χ|≤B) →
    Integrable E ζ ∧ (∫p, |E p| ∂ζ) ≤ 2*B := by
  intro ζ E h
  let F := fun s : ℝ×(S×X) => T s.1 (retainedRead (ouPrecisionClock c v s.1) s.2)
  have hF : Measurable F := by
    apply hT.comp (f:=fun s : ℝ×(S×X) => (s.1,retainedRead (ouPrecisionClock c v s.1) s.2))
    unfold retainedRead OUGradientBudget.observedPair OUIntegratedMark.clock ouPrecisionClock
      VisitSparePrecisionSpeed.spareLogGain VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have eq (p : ℝ) : E p = ∫ z : S×X, F (p,z) ∂μ.prod Γ := by
    exact integral_map (retainedRead_fixed_measurable _).aemeasurable
      ((hT.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  have hE : Measurable E := by
    rw [show E = _ from funext eq]
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  have hOne : bumpLaw a (fun _ => 1)=ζ := by simp [bumpLaw,ζ]
  have h2 := raw_L2 μ hMom hc hc' ha hv (fun _ => 1) (fun _ => le_rfl) T n hC hG hF.aestronglyMeasurable
  change MemLp F 2 ((bumpLaw a (fun _ => 1)).prod (μ.prod Γ)) at h2
  rw [hOne] at h2
  have : IsFiniteMeasure ζ := by
    rw [←hOne]
    exact (bumpLaw_subprobability a (fun _ => 1) (fun _ => le_rfl)).1
  have hi : Integrable E ζ := by
    rw [show E = _ from funext eq]
    exact (h2.integrable (by norm_num)).integral_prod_left
  have hh (s : Bool) := h (signPick s E) (signPick_measurable hE s) (signPick_nonnegative s E)
  have hx (s : Bool) : |∫ p, signPick s E p*E p ∂ζ|≤B := by
    simpa only [bumpLaw_integral a (signPick s E) E (signPick_measurable hE s)
      (fun p => (signPick_nonnegative s E p).1)] using hh s
  refine ⟨hi,?_⟩
  simpa only [two_mul] using signed_window_bounds_abs ζ E hE hi
    ((le_abs_self _).trans (hx true)) ((neg_le_abs _).trans (hx false))
end
end ColdStartV13.VisitHardAbsoluteRead
#print axioms ColdStartV13.VisitHardAbsoluteRead.absolute_read_of_selected

