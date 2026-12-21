import ColdStartV13.VisitAdjointPhysicalMark
import ColdStartV13.VisitBesselWindowPolynomial

/-! The actual physical Bessel mark and its upper/lower transported
moments. The inputs are polynomial regularity of source coefficients and
a Gaussian-tail retained law, not moment hypotheses on the resulting mark. -/
namespace ColdStartV13.VisitAdjointPhysicalMoments

open MeasureTheory ProbabilityTheory Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open ColdStartV13.VisitDerivativeWindowBudget (windowDerivative)
open ColdStartV13.VisitPositionBesselMark (marks)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitAdjointPhysicalMark (physical_mark_polynomial physical_mark_measurable)
open ColdStartV13.VisitBesselWindowPolynomial (actual_bessel_moments_of_polynomial)
open scoped ContDiff

noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => X × X
local notation "Ω" => S × X
local notation "Mark" => I ⊕ (I × I)
local notation "Γ" => stdGaussian X

theorem actual_source_bessel_moments (ν : Measure S) [IsProbabilityMeasure ν] (hν : HasMoment ν)
    {c a v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hv : v ∈ Icc (a+2) (a+3)) (χ : ℝ → ℝ) (hχ : ∀ p, χ p ≤ 1)
    (M : X → X →L[ℝ] X) (w : ℝ → S → X) (hM : Continuous M)
    (hW : ∀ p, ContDiff ℝ 2 (w p))
    (h0m : Measurable (fun q : ℝ × S => w q.1 q.2))
    (h1m : Measurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2))
    (h2m : Measurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2))
    (nM nW : ℕ) {CM CW : ℝ} (hCM : 0 ≤ CM) (hCW : 0 ≤ CW)
    (hMG : ∀ x, ‖M x‖ ≤ CM*(1+‖x‖)^nM)
    (hWG : ∀ p ∈ Icc a (a+1), ∀ z : S,
      ‖w p z‖ ≤ CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (w p) z‖ ≤ CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖ ≤ CW*(1+‖z‖)^nW) :
    let ρ := bumpLaw a χ
    let t := ouPrecisionClock c v
    let g := marks M w
    (∀ᵐ p ∂ρ, ∀ j, MemLp (g p j) 2 (retainedLower ν (t p))) ∧
    (∀ᵐ p ∂ρ, ∀ j i, Integrable (fun z : Ω =>
      readDerivative (g p) j i (retainedRead (t p) z)) (ν.prod Γ)) ∧
    (∀ k : Mark × I, MemLp (fun q : ℝ × S => windowDerivative g c v q.1 k q.2) 2 (ρ.prod ν)) ∧
    Integrable (fun p => ∫ y, ∑ j, (g p j y)^2 ∂retainedLower ν (t p)) ρ := by
  have iOf : Mark → I := Sum.elim id Prod.fst
  have hGm (j : Mark) : Measurable (fun q : ℝ × S => marks M w q.1 j q.2) :=
    (physical_mark_measurable M w hM hW h0m h1m h2m j (iOf j)).1
  have hDm (j : Mark) (i : I) : Measurable (fun q : ℝ × S =>
      readDerivative (marks M w q.1) j i q.2) :=
    (physical_mark_measurable M w hM hW h0m h1m h2m j i).2
  apply actual_bessel_moments_of_polynomial ν hν hc₀ hc₁ ha hv χ hχ (marks M w) hGm hDm
    (C:=((1+CM)*CW)) (by positivity) (nM+nW)
  · intro p hp j z
    obtain ⟨h0,h1,h2⟩ := hWG p hp z
    exact (physical_mark_polynomial M w p z (hW p) j (iOf j) nM nW hCM hCW
      (hMG z.1) h0 h1 h2).1
  · intro p hp j i z
    obtain ⟨h0,h1,h2⟩ := hWG p hp z
    exact (physical_mark_polynomial M w p z (hW p) j i nM nW hCM hCW
      (hMG z.1) h0 h1 h2).2

end
end ColdStartV13.VisitAdjointPhysicalMoments


