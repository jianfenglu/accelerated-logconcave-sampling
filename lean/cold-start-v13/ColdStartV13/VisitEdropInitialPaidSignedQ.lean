import ColdStartV13.VisitEdropInitialQRepresentative
import ColdStartV13.VisitEdropInitialSignedProjection
import ColdStartV13.VisitInitialEntropyInitialSignedAverage
import ColdStartV13.VisitGainTimeTableMaximumFinite
import ColdStartV13.VisitLengthDensity

namespace ColdStartV13.VisitEdropInitialPaidSignedQ
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitActualCurvePositive ColdStartV13.VisitRawLogPrice
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitOuterArithmetic
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitInitialEntropyInitialSignedAverage
open ColdStartV13.VisitInitialEntropySignedWitnessCompare
open ColdStartV13.VisitEdropInitialCompactSigned ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitEdropInitialSignedSetup
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Ω" => Realization d
local notation "Wn" => VisitTerminalAllLabels.size

def A (C : Data d) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ) (jstep step time : ℕ)
    (v : Ω×ℝ) : ℝ :=
  let g₁ := readScalar v.1 step 0
  let g₂ := readScalar v.1 step 1
  let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
  let ζ : Fin n→ℝ := fun _=>1
  let μ := rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time g₁ g₂ (paths C.p h) ζ (clip C v.2)
  let R := lift (d:=d) (basis (0:Fin (n+1)))
  ∫ y,j (gibbs (scaledPotential C.U C.a)) R (chartT C.frame C.p1 R) (1/2) y ∂μ

def budget (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos : ℝ≥0∞) : ℝ≥0∞ :=
  C.maximum step Λ+Ipos+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
    ENNReal.ofReal (Precision.ε₀ C.A C.k)^2

def error (C : Data d) (B : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (1/2:ℝ)*(ENNReal.ofReal C.a*
    (1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*Data.pricePolynomial C.q⁻¹)*B)+
      ENNReal.ofReal (Real.sqrt C.a)*B

theorem error_finite (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞) (hI : Ipos≠⊤)
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) :
    error C (budget C step Λ ν Ipos) ≠ ⊤ := by
  have hT := VisitGainTimeTableMaximumFinite.fin C step Λ ν hKL
  have hB : budget C step Λ ν Ipos≠⊤ := by
    unfold budget Data.excess
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hT,hI⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩,
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩
  have hPoly : Data.pricePolynomial C.q⁻¹≠⊤ := by
    unfold Data.pricePolynomial
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    refine ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,?_⟩
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top (by norm_num)
      exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,ENNReal.ofReal_ne_top⟩
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩
  have hA : 1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*Data.pricePolynomial C.q⁻¹≠⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPoly⟩
  unfold error
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) hB),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB⟩

/-- The original initial signed-clock cost is paid on an actual Borel
representative, without choosing a version independently for each
precision or losing the sign at the outer sample. -/
theorem manuscript : ∃ Amin:ℕ,∀{d h:ℕ} (C : Data d) (_hA : Amin≤C.A) (_hH : h+1=C.H)
    (_i : ClockScheduledTableAddresses.Root C.p)
    (_a : ClockScheduledTableAddresses.Prefix C.p C.H) (_u : C.ClockChoice)
    (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep step time : ℕ)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞),
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
      (∫⁻ o,∫⁻ w,ENNReal.ofReal
        |A (h:=h) C depth ξ history jstep step time (o,w)-Q (h:=h) C depth ξ history jstep step (o,w)|
        ∂bracketMeasure C.L ∂baseMeasure d) ≤ error C (budget C step Λ ν Ipos) := by
  obtain ⟨Amin,hMin⟩ := VisitInitialEntropyInitialSignedAverage.manuscript
  refine ⟨Amin,?_⟩
  intro d h C hA hH i a u depth ξ hξ history jstep step time ν _ Ipos Λ hKL
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  obtain ⟨k,hk,e,he,hPay⟩ := hMin (h:=h) C hA hH i a u depth hξ history jstep step time ν Ipos hKL
  let S : Realization d→ℝ→Setup d h := fun o w=>
    ⟨C,depth,ξ,history,jstep,time,readScalar o step 0,readScalar o step 1,clip C w⟩
  let Q' : Realization d→ℝ→ℝ := fun o w=>(S o w).nativeQ (k (clip C w)) (e o w)
  have hQ (o : Realization d) (w : ℝ) : Q' o w=Q (h:=h) C depth ξ history jstep step (o,w) := by
    let q := S o w
    have hw := (clip_bounds C w).1
    obtain ⟨hC,hP,hL⟩ := hk (clip C w) hw
    have hNative : q.good (k (clip C w)) := hL
    have h := q.actual_signedQ hξ hw (k (clip C w)) hC hP hNative (e o w) (he o w)
    exact h
  change (∫⁻ (o : Realization d),∫⁻ w,ENNReal.ofReal
    |A (h:=h) C depth ξ history jstep step time (o,w)-Q' o w| ∂bracketMeasure C.L ∂baseMeasure d) ≤
    error C (budget C step Λ ν Ipos) at hPay
  calc
    _ = ∫⁻ (o : Realization d),∫⁻ w,ENNReal.ofReal |A (h:=h) C depth ξ history jstep step time (o,w)-Q' o w|
        ∂bracketMeasure C.L ∂baseMeasure d := by
      apply lintegral_congr
      intro o
      apply lintegral_congr
      intro w
      rw [hQ]
    _ ≤ _ := hPay

end
end ColdStartV13.VisitEdropInitialPaidSignedQ
#print axioms ColdStartV13.VisitEdropInitialPaidSignedQ.error_finite
#print axioms ColdStartV13.VisitEdropInitialPaidSignedQ.manuscript
