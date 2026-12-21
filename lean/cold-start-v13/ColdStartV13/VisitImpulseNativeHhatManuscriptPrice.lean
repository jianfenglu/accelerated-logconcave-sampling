import ColdStartV13.VisitCoefficientZeroOriginAbsorption
import ColdStartV13.VisitImpulseNativeHhatAvBound
import ColdStartV13.VisitImpulseNativeHhatTailAbsorb
import ColdStartV13.VisitImpulseLocalSelectedBudget

namespace ColdStartV13.VisitImpulseNativeHhatManuscriptPrice
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.VisitImpulseNativeMixedBill ColdStartV13.VisitImpulseNativeHhatFixedLengthCap
open ColdStartV13.VisitImpulseNativeHhatLocalPoint ColdStartV13.VisitImpulseNativeHhatTailAbsorb
open ColdStartV13.VisitImpulseLocalClockActualSelected
open ColdStartV13.OuterTableColumns ColdStartV13.VisitLengthDensity ColdStartV13.VisitLengthEnds
open scoped ENNReal
noncomputable section
variable {d : ℕ}

def price (C : Data d) : ℝ≥0∞ :=
  ENNReal.ofReal (cutoffConstant C.L)*(1+4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C)*
    pricePolynomial C.q⁻¹)+coeff C

/-- True sampled local hhat·Δ clock slice: original manuscript aT with
only an explicit q-polynomial factor, including the original length
endpoints. The conditional analysis law and both marks stay unchanged. -/
theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d) (_hA : Amin ≤ C.A)
    (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (_hKL : klDiv Λ (ν.prod (stdGaussian (Space d))) ≠ ⊤) (Ipos : ℝ≥0∞)
    {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H),
    (∫⁻ s,∫⁻ x,∫⁻ p,cross C u Λ x i a ζ s (max 10 p) ∂bracketMeasure C.L ∂Λ.fst
      ∂law d step) ≤ price C*ENNReal.ofReal C.a*manuscriptT C step Λ ν Ipos := by
  obtain ⟨Amin,HA⟩:=VisitImpulseNativeHhatAvBound.actual
  refine ⟨Amin,?_⟩
  intro d C hA step Λ _ ν _ hKL Ipos t ht u i a ζ
  let T := manuscriptT C step Λ ν Ipos
  let K := ENNReal.ofReal C.a
  let P := 4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C)*pricePolynomial C.q⁻¹
  let Cut := ENNReal.ofReal (cutoffConstant C.L)
  have hE : Precision.ε₀ C.A C.k=(base C)⁻¹ := Precision.ε₀_dyadic C.k16 (s:=C.s) rfl
  have hT₀ : ENNReal.ofReal ((base C)⁻¹^2)≤T := by
    have hε : 0≤Precision.ε₀ C.A C.k :=
      (Precision.ε₀_pos (by have := C.k16; omega)).le
    rw [←hE,ENNReal.ofReal_pow hε 2]
    exact le_add_of_nonneg_left zero_le
  have hO : 2*width C≤K*T := VisitCoefficientZeroOriginAbsorption.anchor C T hT₀
  have hM : mult C*bill C step Λ ν Ipos = P*(K*T) := by
    unfold mult bill
    rw [mul_comm (VisitCoefficientLocalPolynomial.poly C) C.a,
      ENNReal.ofReal_mul C.pars.1.le]
    change 4*(K*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C))*
      (pricePolynomial C.q⁻¹*T)=_
    unfold P
    ring
  have hT₁ : ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
      ENNReal.ofReal (Precision.ε₀ C.A C.k)^2≤T := by
    unfold T manuscriptT
    rw [add_assoc]
    exact le_add_of_nonneg_left zero_le
  have hTail := (VisitImpulseNativeHhatTailAbsorb.actual C Λ ν).trans (mul_le_mul' le_rfl hT₁)
  apply (HA C hA step Λ ν hKL Ipos ht u i a ζ).trans
  calc
    _≤Cut*(K*T+P*(K*T))+(coeff C*K)*T :=
      add_le_add (mul_le_mul' le_rfl (add_le_add hO hM.le)) hTail
    _=price C*K*T:=by unfold price; change Cut*(K*T+P*(K*T))+_= (Cut*(1+P)+coeff C)*K*T; ring

end
end ColdStartV13.VisitImpulseNativeHhatManuscriptPrice
#print axioms ColdStartV13.VisitImpulseNativeHhatManuscriptPrice.actual
