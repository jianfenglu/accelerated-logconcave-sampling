import ColdStartV13.VisitPositionClockMarker
import ColdStartV13.VisitPositionClockOUPrice

/-! Source composition of the Bessel and OU time bounds for the two
squared costs of the literal Appendix-B clock. The only input pricing
premises are for the curvature and mixed scores individually. -/
namespace ColdStartV13.VisitClockPositionPricing
open MeasureTheory ProbabilityTheory Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionBesselMark
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitPositionClockOUPrice (mixedEnergy)
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitDerivativeWindowBudget (windowDerivative)
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open ColdStartV13.VisitGramGeometry (hsSq)
open scoped ContDiff
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "S" => (V I×V I)
local notation "Op" => (V I →L[ℝ] V I)
local notation "Mark" => I ⊕ (I×I)
local notation "Γ" => (stdGaussian (V I))

/-- The actual selected operator costs are exactly the two budgets
integrated against the same sign-selection measure. -/
theorem actual_clock_position_price (μ : Measure S) [IsProbabilityMeasure μ]
    {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (M : V I → Op) (K : ℝ → S → ℝ) (hM : Continuous M)
    (Ew Eu : ℝ) (hEw : 0≤Ew) :
    let ρ := volume.restrict (Icc a (a+1))
    let w := fun p => momScore (K p)
    let H := fun p => ∫ o, ‖M o.1 (w p o)‖^2 ∂retainedLower μ (ouPrecisionClock c v p)
    let Q := fun p => ∫ o, mixedEnergy (K p) o ∂retainedLower μ (ouPrecisionClock c v p)
    (∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p)) →
    (∀ᵐ y : S ∂μ, positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v y.2) y.1) →
    (∀ᵐ p ∂bumpLaw a χ, ∀ j, MemLp (marks M w p j) 2 (retainedLower μ (ouPrecisionClock c v p))) →
    (∀ᵐ p ∂bumpLaw a χ, ∀ j i, Integrable (fun z : S×V I =>
      readDerivative (marks M w p) j i (retainedRead (ouPrecisionClock c v p) z)) (μ.prod Γ)) →
    (∀ k : Mark×I, MemLp
      (fun q : ℝ×S => windowDerivative (marks M w) c v q.1 k q.2) 2 ((bumpLaw a χ).prod μ)) →
    Integrable (fun p => ∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (K p) o
      ∂retainedLower μ (ouPrecisionClock c v p)) (bumpLaw a χ) →
    (∀ᵐ p ∂ρ, Integrable (fun o => ‖M o.1 (w p o)‖^2)
      (retainedLower μ (ouPrecisionClock c v p)) ∧
      Integrable (mixedEnergy (K p)) (retainedLower μ (ouPrecisionClock c v p))) →
    Integrable (fun p => χ p*H p) ρ → Integrable (fun p => χ p*Q p) ρ →
    (∀ᵐ p ∂ρ, H p ≤ Ew) → (∫ p, χ p*Q p ∂ρ) ≤ 4*v^2*Eu →
    (∫ y : S, hsSq (std (I:=I)) ((M y.1).comp (selectedBlock w c a v χ y.2 y.1))+
      localClockJet w c a v χ y.1 y.2 ∂μ) ≤ (4*v^2)*(Ew+4*v^2*Eu) := by
  intro ρ w H Q hw he hNorm hD hKernel hInt hSplit hHi hQi hW hU
  have hClock := actual_selected_clock_mark_budget μ hc₀ hc₁ ha hv χ hχM hχ M w hM hw he
    hNorm hD hKernel hInt
  apply hClock.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hEq : (∫ p, χ p*(∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (K p) o
      ∂retainedLower μ (ouPrecisionClock c v p)) ∂ρ) =
      ∫ p, (χ p*H p)+(χ p*Q p) ∂ρ := by
    apply integral_congr_ae
    filter_upwards [hSplit] with p hp
    rw [integral_add hp.1 hp.2,mul_add]
  change (∫ p, χ p*(∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (K p) o
    ∂retainedLower μ (ouPrecisionClock c v p)) ∂ρ) ≤ Ew+4*v^2*Eu
  have hC : IsFiniteMeasure ρ := by
    unfold ρ
    infer_instance
  have hHH : (∫ p, χ p*H p ∂ρ) ≤ Ew := by
    calc
      _ ≤ ∫ _ : ℝ, Ew ∂ρ := integral_mono_ae hHi (integrable_const _) <|
        hW.mono fun p hp => (mul_le_mul_of_nonneg_left hp (hχ p).1).trans
          (mul_le_of_le_one_left hEw (hχ p).2)
      _ = _ := by
        rw [integral_const]
        simp [measureReal_def,ρ,Real.volume_Icc]
  rw [hEq,integral_add hHi hQi]
  exact add_le_add hHH hU

end
end ColdStartV13.VisitClockPositionPricing
