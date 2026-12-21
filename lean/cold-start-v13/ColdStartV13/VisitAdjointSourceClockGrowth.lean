import ColdStartV13.VisitAdjointRawClockGrowth
import ColdStartV13.VisitActualAdjointClock
import ColdStartV13.VisitPositionClockMarker

namespace ColdStartV13.VisitAdjointSourceClockGrowth

open MeasureTheory ProbabilityTheory Filter Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitDerivativeBump (bumpLaw bumpLaw_supported bumpLaw_subprobability)
open ColdStartV13.VisitActualAdjointClock (norm_clockRead_le selected_precision_time_nonneg)
open ColdStartV13.VisitAdjointRawClockGrowth (polynomial_gaussian_average)
open scoped ContDiff
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X

omit [DecidableEq I] in
private theorem momentumBlock_op_bound (w : S → X) (z : S) :
    ‖momentumBlock w z‖ ≤ ‖fderiv ℝ w z‖ := by
  apply (momentumBlock w z).opNorm_le_bound (norm_nonneg (fderiv ℝ w z))
  intro u
  change ‖fderiv ℝ w z (0,u)‖ ≤ _
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using
    (fderiv ℝ w z).le_opNorm (0,u)

omit [DecidableEq I] in
private theorem retainedBlock_jet_op_bound (w : ℝ → S → X) (c v : ℝ) (o x : X) (q : ℝ × X)
    (hW : ContDiff ℝ 2 (w q.1)) :
    ‖fderiv ℝ (fun y => retainedBlock w c v o y q) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ (w q.1)) (x,lowerMomentum c v q.1 o q.2)‖ := by
  let D := fderiv ℝ (fderiv ℝ (w q.1)) (x,lowerMomentum c v q.1 o q.2)
  apply (fderiv ℝ (fun y => retainedBlock w c v o y q) x).opNorm_le_bound (norm_nonneg D)
  intro u
  apply ((fderiv ℝ (fun y => retainedBlock w c v o y q) x) u).opNorm_le_bound (by positivity)
  intro z
  rw [retainedBlock_jet w c v o x q hW]
  change ‖D (u,0) (0,z)‖ ≤ _
  have hu : ‖D (u,0)‖ ≤ ‖D‖*‖u‖ := by
    simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using D.le_opNorm (u,0)
  calc
    _ ≤ ‖D (u,0)‖*‖z‖ := by
      simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using (D (u,0)).le_opNorm (0,z)
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)

omit [DecidableEq I] in
/-- Global polynomial growth of the actual integrated T and its first
position derivative. The lower observation and sign-selecting bump remain
exact, and Gaussian averaging preserves the polynomial degree. -/
theorem actual_source_clock_polynomial (w : ℝ → S → X)
    {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ → ℝ) (hχ : ∀ p, χ p ≤ 1)
    (hW : ∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (w p))
    (hEnv : ∀ y : S, positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v y.2) y.1)
    (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hGrow : ∀ p ∈ Icc a (a+1), ∀ y : S,
      ‖fderiv ℝ (w p) y‖ ≤ C*(1+‖y‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) y‖ ≤ C*(1+‖y‖)^n) :
    let M := (bumpLaw a χ).real univ * (∫ z : X, (1+‖z‖)^n ∂Γ)
    ∀ y : S,
      ‖selectedBlock w c a v χ y.2 y.1‖ ≤ (C*M)*(1+‖y‖)^n ∧
      ‖fderiv ℝ (selectedBlock w c a v χ y.2) y.1‖ ≤ (C*M)*(1+‖y‖)^n := by
  intro M y
  let ρ := bumpLaw a χ
  let : IsFiniteMeasure ρ := (bumpLaw_subprobability a χ hχ).1
  let B (y : S) (q : ℝ × X) := retainedBlock w c v y.2 y.1 q
  let D (y : S) (q : ℝ × X) := fderiv ℝ (fun u => retainedBlock w c v y.2 u q) y.1
  have hρ : ∀ᵐ q : ℝ × X ∂ρ.prod Γ, q.1 ∈ Icc a (a+1) :=
    (measurePreserving_fst (μ:=ρ) (ν:=Γ)).quasiMeasurePreserving.ae (bumpLaw_supported a χ)
  have hBd (y : S) : ∀ᵐ q ∂ρ.prod Γ,
      ‖B y q‖ ≤ C*(1+‖y‖)^n*(1+‖q.2‖)^n ∧
      ‖D y q‖ ≤ C*(1+‖y‖)^n*(1+‖q.2‖)^n := by
    filter_upwards [hρ] with q hq
    let u := lowerMomentum c v q.1 y.2 q.2
    have hu : ‖u‖ ≤ ‖y.2‖+‖q.2‖ :=
      norm_clockRead_le (selected_precision_time_nonneg hc₀ hc₁ ha hq hv) y.2 q.2
    have hL : ‖(y.1,u)‖ ≤ ‖y‖+‖q.2‖ := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨(le_max_left ‖y.1‖ ‖y.2‖).trans (le_add_of_nonneg_right (norm_nonneg _)),
        hu.trans (add_le_add_left (le_max_right ‖y.1‖ ‖y.2‖) _)⟩
    have hP : C*(1+‖(y.1,u)‖)^n ≤ C*(1+‖y‖)^n*(1+‖q.2‖)^n := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖(y.1,u)‖)
        (show 1+‖(y.1,u)‖ ≤ (1+‖y‖)*(1+‖q.2‖) by
          nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg q.2)]) n
      rw [mul_pow] at h
      exact (mul_le_mul_of_nonneg_left h hC).trans_eq (by ring)
    obtain ⟨h₁,h₂⟩ := hGrow q.1 hq (y.1,u)
    exact ⟨(momentumBlock_op_bound (w q.1) (y.1,u)).trans (h₁.trans hP),
      (retainedBlock_jet_op_bound w c v y.2 y.1 q (hW q.1 hq)).trans (h₂.trans hP)⟩
  refine ⟨polynomial_gaussian_average ρ Γ B n hC (fun z => (hBd z).mono fun _ h => h.1) y,?_⟩
  have hDer := (selectedBlock_hasFDerivAt w c a v χ y.1 y.2
    ((bumpLaw_supported a χ).mono hW) (hEnv y)).2.2.fderiv
  rw [hDer]
  exact polynomial_gaussian_average ρ Γ D n hC (fun z => (hBd z).mono fun _ h => h.2) y

end
end ColdStartV13.VisitAdjointSourceClockGrowth

