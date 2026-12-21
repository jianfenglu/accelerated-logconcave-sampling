import ColdStartV13.VisitActualBesselPriceInputs
import ColdStartV13.VisitActualClockWindowSupport

namespace ColdStartV13.VisitActualWindowBesselPriceInputs
open ColdStartV13.VisitActualClockWindowSupport
open ColdStartV13.VisitActualBesselPriceInputs
open MeasureTheory ProbabilityTheory Set Filter Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitPositionClockOUPrice (mixedEnergy)
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitPositionBesselMark
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open ColdStartV13.VisitDerivativeWindowBudget (windowDerivative)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitAdjointPhysicalMoments (actual_source_bessel_moments)
open scoped ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 20
set_option synthInstance.maxSize 1024
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Mark" => I ⊕ (I × I)
local notation "Γ" => stdGaussian X

theorem actual_window_bessel_price_inputs (μ : Measure S) [IsProbabilityMeasure μ] (hμ : HasMoment μ)
    {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (M : X → X →L[ℝ] X) (hM : Continuous M) (G : ℝ → S → ℝ)
    (hG : ∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (G p))
    (nM nW : ℕ) {CM CW : ℝ} (hCM : 0≤CM) (hCW : 0≤CW)
    (hMG : ∀ x, ‖M x‖≤CM*(1+‖x‖)^nM) :
    let w := fun p => momScore (G p)
    let t := ouPrecisionClock c v
    let B := bumpLaw a χ
    let ρ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let H := fun p => ∫ o, ‖M o.1 (w p o)‖^2 ∂retainedLower μ (t p)
    let Q := fun p => ∫ o, mixedEnergy (G p) o ∂retainedLower μ (t p)
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (w p)) →
    Measurable (fun q : ℝ×S => w q.1 q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    (∀ p∈Icc a (a+1), ∀ z : S, ‖w p z‖≤CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (w p) z‖≤CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤CW*(1+‖z‖)^nW) →
    (∀ᵐ p ∂ρ, Integrable (mixedEnergy (G p)) (retainedLower μ (t p))) ∧
    (∀ᵐ p ∂B, ∀ j, MemLp (marks M w p j) 2 (retainedLower μ (t p))) ∧
    (∀ᵐ p ∂B, ∀ j i, Integrable (fun z : S×X =>
      readDerivative (marks M w p) j i (retainedRead (t p) z)) (μ.prod Γ)) ∧
    (∀ k : Mark×I, MemLp (fun q : ℝ×S => windowDerivative (marks M w) c v q.1 k q.2) 2
      (B.prod μ)) ∧
    Integrable (fun p => ∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (G p) o
      ∂retainedLower μ (t p)) B ∧
    Integrable (fun p => χ p*H p) ρ ∧ Integrable (fun p => χ p*Q p) ρ := by
  intro w t B ρ H Q hW h0 h1 h2 hWG
  let G' : ℝ → S → ℝ := fun p => G (clipPrecision a p)
  let w' : ℝ → S → X := fun p => w (clipPrecision a p)
  let F : ℝ × S → ℝ × S := fun q => (clipPrecision a q.1,q.2)
  have hF : Measurable F := ((clipPrecision_measurable a).comp measurable_fst).prodMk measurable_snd
  have h0' : Measurable (fun q : ℝ×S => w' q.1 q.2) := by
    change Measurable ((fun q : ℝ×S => w q.1 q.2) ∘ F)
    exact h0.comp hF
  have h1' : Measurable (fun q : ℝ×S => fderiv ℝ (w' q.1) q.2) := by
    change Measurable ((fun q : ℝ×S => fderiv ℝ (w q.1) q.2) ∘ F)
    exact h1.comp hF
  have h2' : Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w' q.1)) q.2) := by
    change Measurable ((fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) ∘ F)
    exact h2.comp hF
  have hG' (p : ℝ) : ContDiff ℝ 2 (G' p) := hG (clipPrecision a p) (clipPrecision_mem a p)
  have hW' (p : ℝ) : ContDiff ℝ 2 (w' p) := hW (clipPrecision a p) (clipPrecision_mem a p)
  have hGrowth' (p : ℝ) (_hp : p∈Icc a (a+1)) (z : S) :
      ‖w' p z‖≤CW*(1+‖z‖)^nW ∧ ‖fderiv ℝ (w' p) z‖≤CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (fderiv ℝ (w' p)) z‖≤CW*(1+‖z‖)^nW :=
    hWG (clipPrecision a p) (clipPrecision_mem a p) z
  obtain ⟨hQF,hN,hD,hK,hI,hH,hQ⟩ := @actual_bessel_price_inputs I _ _ μ _ hμ c a v hc₀ hc₁ ha hv χ hχM hχ M hM G'
    hG' nM nW CM CW hCM hCW hMG hW' h0' h1' h2' hGrowth'
  have hb : ∀ᵐ p ∂B, p∈Icc a (a+1) := bumpLaw_supported a χ
  have hr : ∀ᵐ p ∂ρ, p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  have he (p : ℝ) (hp : p∈Icc a (a+1)) : G' p = G p := congrArg G (clipPrecision_eq hp)
  have hm (p : ℝ) (hp : p∈Icc a (a+1)) : marks M (fun z => momScore (G' z)) p = marks M w p := by
    change marks M w (clipPrecision a p) = marks M w p
    rw [clipPrecision_eq hp]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [hQF,hr] with p h hp
    simpa only [he p hp] using h
  · filter_upwards [hN,hb] with p h hp
    simpa only [hm p hp] using h
  · filter_upwards [hD,hb] with p h hp
    simpa only [hm p hp] using h
  · intro k
    apply (hK k).ae_eq
    have hz := (measurePreserving_fst (μ:=B) (ν:=μ)).quasiMeasurePreserving.ae hb
    filter_upwards [hz] with z hz
    simp only [windowDerivative,hm z.1 hz]
  · apply hI.congr
    filter_upwards [hb] with p hp
    simp only [he p hp]
    rfl
  · apply hH.congr
    filter_upwards [hr] with p hp
    simp only [he p hp]
    rfl
  · apply hQ.congr
    filter_upwards [hr] with p hp
    simp only [he p hp]
    rfl

end
end ColdStartV13.VisitActualWindowBesselPriceInputs
