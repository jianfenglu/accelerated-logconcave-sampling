import ColdStartV13.VisitNativeUnitTameDensity
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitTerminalAllLabels

/-! Finite-precision raw Gaussian bounds transport through the actual
chosen chart. The witness has the old measure itself, with positive
Haar density and polynomial log-score, not a conditional replacement. -/
namespace ColdStartV13.VisitGainTimeNativeFiniteSideDensity
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitActualRawGaussianBounds (actual_native_raw_gaussian_bounds)
noncomputable section
variable {d h : ℕ}
local notation "Wn" => VisitTerminalAllLabels.size

theorem finite (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin (Wn C.p h)→List (Edge C.p)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let M := State d (n+1)
    ∀ e : M≃M, ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm → Priced e → Priced e.symm →
      ∃ f : M→ℝ,
        (rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time g₁ g₂ paths ζ p).map e=
          densityLaw (vol d (n+1)) f ∧ ContDiff ℝ 2 f ∧ TameRatio f 1 := by
  intro n M e hE hI hP hPI
  apply VisitNativeUnitTameDensity.observed _ e hE hI hP hPI
  obtain ⟨f,hF,hS,_,⟨D,hD,hRat⟩,B,c,L,b,hB,hc,hL,hb,hUp,hLo⟩ :=
    actual_native_raw_gaussian_bounds C.frame depth hξ history jstep (h+1) (Wn C.p h)
      time C.p1 g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  refine ⟨f,hF,hS,hS.of_le (by norm_num),B,L,c,b,D,hB,hL,hc,hb,hD.le,hUp,hLo,?_⟩
  intro y
  simpa only [pow_one] using hRat y

#print axioms finite
end
end ColdStartV13.VisitGainTimeNativeFiniteSideDensity
