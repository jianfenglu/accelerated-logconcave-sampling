import ColdStartV13.VisitEdropInitialPaidSignedQ
import ColdStartV13.VisitImpulseClockQEnvelopeCoefficients
import Mathlib.Tactic.Finiteness

/-! All finite conversions in the final real signed entropy
comparison use the actual manuscript budget, not a new integrability
or pointwise clock hypothesis. -/
namespace ColdStartV13.VisitEdropClockBillFinite
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitEdropInitialPaidSignedQ
open ColdStartV13.VisitImpulseClockQEnvelope
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem budget_finite (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞) (hI : Ipos≠⊤)
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) :
    budget C step Λ ν Ipos≠⊤ := by
  have hT := VisitGainTimeTableMaximumFinite.fin C step Λ ν hKL
  unfold budget Data.excess
  exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hT,hI⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩,
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩

theorem q_finite (b : ℝ) : qEnvelope b≠⊤ := VisitImpulseClockQEnvelope.q_finite b

/-- The exact q-only envelope gives finiteness for any actual clock price
once its separate domination proof is available. -/
theorem price_finite_of_envelope {C : ℝ≥0∞} (b : ℝ) (h : C≤qEnvelope b) : C≠⊤ :=
  ne_top_of_le_ne_top (q_finite b) h

/-- Pure final combination of the original root payment and the two
genuine local numerical bills on one budget. This supplies no local bound. -/
theorem sum_original (C : Data d) (B E S T scorePrice lagPrice : ℝ≥0∞)
    (hr : E≤error C B)
    (hs : S≤scorePrice*ENNReal.ofReal C.a*B)
    (ht : T≤lagPrice*ENNReal.ofReal C.a*B) :
    E+S+T≤(rootAt C.q⁻¹+1+scorePrice+lagPrice)*ENNReal.ofReal (Real.sqrt C.a)*B := by
  let aR := ENNReal.ofReal C.a
  let aS := ENNReal.ofReal (Real.sqrt C.a)
  have ha : aR≤aS := by
    apply ENNReal.ofReal_le_ofReal
    have hs₁ := Real.sqrt_le_one.mpr C.pars.2.1
    have hs₀ := Real.sqrt_nonneg C.a
    have hsq := Real.sq_sqrt C.pars.1.le
    nlinarith only [hsq,mul_nonneg hs₀ (sub_nonneg.mpr hs₁)]
  have hcoef : rootAt C.q⁻¹=ENNReal.ofReal (1/2:ℝ)*
      (1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*Data.pricePolynomial C.q⁻¹) := rfl
  have he : error C B=rootAt C.q⁻¹*aR*B+aS*B := by
    rw [hcoef]
    unfold error aR aS
    ring
  have hscale (c : ℝ≥0∞) : c*aR*B≤c*aS*B :=
    mul_le_mul' (mul_le_mul' le_rfl ha) le_rfl
  calc
    _≤(rootAt C.q⁻¹*aR*B+aS*B)+(scorePrice*aR*B)+(lagPrice*aR*B) :=
      add_le_add (add_le_add (hr.trans_eq he) hs) ht
    _≤(rootAt C.q⁻¹*aS*B+aS*B)+(scorePrice*aS*B)+(lagPrice*aS*B) :=
      add_le_add (add_le_add (add_le_add (hscale _) le_rfl) (hscale _)) (hscale _)
    _=_ := by dsimp only [aS]; ring

/-- Convert the exact original combined bound into real charges, and
record finiteness of each actual bill for the subsequent signed proof. -/
theorem real_parts {W K A B : ℝ≥0∞} (hW : W≠⊤) (h : (K+A)+B≤W) :
    K≠⊤ ∧ A≠⊤ ∧ B≠⊤ ∧ K.toReal+A.toReal+B.toReal≤W.toReal := by
  have hf := ne_top_of_le_ne_top hW h
  obtain ⟨hKA,hB⟩ := ENNReal.add_ne_top.1 hf
  obtain ⟨hK,hA⟩ := ENNReal.add_ne_top.1 hKA
  have hR := ENNReal.toReal_mono hW h
  rw [ENNReal.toReal_add hKA hB,ENNReal.toReal_add hK hA] at hR
  exact ⟨hK,hA,hB,hR⟩


end
end ColdStartV13.VisitEdropClockBillFinite
#print axioms ColdStartV13.VisitEdropClockBillFinite.budget_finite
#print axioms ColdStartV13.VisitEdropClockBillFinite.q_finite
#print axioms ColdStartV13.VisitEdropClockBillFinite.price_finite_of_envelope
#print axioms ColdStartV13.VisitEdropClockBillFinite.real_parts
#print axioms ColdStartV13.VisitEdropClockBillFinite.sum_original
