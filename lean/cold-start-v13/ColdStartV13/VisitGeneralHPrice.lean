import ColdStartV13.VisitGeneralHField
import ColdStartV13.VisitGeneralHProjection
import ColdStartV13.VisitClockPositionPricing
namespace ColdStartV13.VisitGeneralHPrice
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitGeneralGainBudget ColdStartV13.VisitGeneralGainMatrix
open ColdStartV13.VisitGeneralSelectedScore (chosen)
open ColdStartV13.VisitGeneralHField (block jet)
open ColdStartV13.VisitGeneralHWindow (wd)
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

theorem composed (μ : Measure S) [IsProbabilityMeasure μ]
    (t : ℝ→ℝ) {a Z Uq : ℝ} (hZ : 0≤Z) (hTime : ∀p∈Icc a (a+1), 0<t p ∧ (√(1-Real.exp (-2*t p)))⁻¹^2≤Z)
    (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (M : V I → Op) (K : ℝ → S → ℝ) (hM : Continuous M)
    (Ew Eu : ℝ) (hEw : 0≤Ew) :
    let ρ := volume.restrict (Icc a (a+1))
    let w := fun p => momScore (K p)
    let H := fun p => ∫ o, ‖M o.1 (w p o)‖^2 ∂retainedLower μ (t p)
    let Q := fun p => ∫ o, mixedEnergy (K p) o ∂retainedLower μ (t p)
    (∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p)) →
    (∀ᵐ y : S ∂μ, positionEnvelope ((bumpLaw a χ).prod Γ) (block w t y.2) y.1) →
    (∀ᵐ p ∂bumpLaw a χ, ∀ j, MemLp (marks M w p j) 2 (retainedLower μ (t p))) →
    (∀ᵐ p ∂bumpLaw a χ, ∀ j i, Integrable (fun z : S×V I =>
      readDerivative (marks M w p) j i (retainedRead (t p) z)) (μ.prod Γ)) →
    (∀ k : Mark×I, MemLp
      (fun q : ℝ×S => wd (marks M w) t q.1 k q.2) 2 ((bumpLaw a χ).prod μ)) →
    Integrable (fun p => ∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (K p) o
      ∂retainedLower μ (t p)) (bumpLaw a χ) →
    (∀ᵐ p ∂ρ, Integrable (fun o => ‖M o.1 (w p o)‖^2)
      (retainedLower μ (t p)) ∧
      Integrable (mixedEnergy (K p)) (retainedLower μ (t p))) →
    Integrable (fun p => χ p*H p) ρ → Integrable (fun p => χ p*Q p) ρ →
    (∀ᵐ p ∂ρ, H p ≤ Ew) → (∫ p, χ p*Q p ∂ρ) ≤ Uq*Eu →
    (∫ y : S, hsSq (std (I:=I)) ((M y.1).comp (chosen w t a χ y.2 y.1))+
      jet w t a χ y.1 y.2 ∂μ) ≤ Z*(Ew+Uq*Eu) := by
  intro ρ w H Q hw he hNorm hD hKernel hInt hSplit hHi hQi hW hU
  have hClock := VisitGeneralHField.actual_selected_clock_mark_budget μ t hTime χ hχM hχ M w hM hw he
    hNorm hD hKernel hInt
  apply hClock.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hEq : (∫ p, χ p*(∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (K p) o
      ∂retainedLower μ (t p)) ∂ρ) =
      ∫ p, (χ p*H p)+(χ p*Q p) ∂ρ := by
    apply integral_congr_ae
    filter_upwards [hSplit] with p hp
    rw [integral_add hp.1 hp.2,mul_add]
  change (∫ p, χ p*(∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (K p) o
    ∂retainedLower μ (t p)) ∂ρ) ≤ Ew+Uq*Eu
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

def besselFactor (v σ : ℝ) := (1+2*σ)/σ*v^2
theorem time_bound {g dg : ℝ→ℝ} {a v σ η : ℝ} (C : Chart g dg a v σ η) (ha : 10≤a) (hshift : a+2≤v) :
    0≤besselFactor v σ ∧ ∀p∈Icc a (a+1),0<time g v p ∧ (√(1-Real.exp (-2*time g v p)))⁻¹^2≤besselFactor v σ := by
  have hσ := C.rate
  have hv : 1≤v := by linarith
  have hv' : 0<v := by linarith
  refine ⟨by dsimp [besselFactor]; positivity,?_⟩
  intro p hp
  have hn := observation_noise C.toWindow hv hshift hp
  rw [show -(2*time g v p)= -2*time g v p by ring] at hn
  have hfloor : 0<(σ/(1+2*σ))/v^2 := by positivity
  have hpos := hfloor.trans_le hn
  refine ⟨(attenuation C.toWindow hp).1,?_⟩
  rw [inv_pow,Real.sq_sqrt hpos.le]
  exact ((inv_le_inv₀ hpos hfloor).2 hn).trans_eq (by unfold besselFactor; field_simp)
end
end ColdStartV13.VisitGeneralHPrice
#print axioms ColdStartV13.VisitGeneralHPrice.composed
#print axioms ColdStartV13.VisitGeneralHPrice.time_bound
