import ColdStartV13.VisitImpulseLocalClockSelectedSum
import ColdStartV13.VisitEdropClockPriceFinite
import ColdStartV13.VisitImpulseLocalSelectedBudget
import ColdStartV13.VisitImpulseLocalClockAvFinal
import ColdStartV13.VisitImpulseLocalClockAvSelection
import ColdStartV13.VisitImpulseLocalAvTailAbsorb

/-! The complete original signed local momentum-clock contribution
over the selected physical addresses and actual sampled length, with a
universal explicit polynomial multiplying the original aT quantity.
The initial force/Neumann and the hhat/entropy terms are separate. -/
namespace ColdStartV13.VisitImpulseLocalClockActualSelected
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientPrecisionCeiling
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitCoefficientLocalPolynomial
open ColdStartV13.VisitImpulseLocalClockOmegaFinal ColdStartV13.VisitImpulseLocalClockFixedPrice
open ColdStartV13.VisitImpulseLocalClockJointSelection ColdStartV13.VisitImpulseLocalClockSelectedSum
open ColdStartV13.VisitInitialEntropyActualAverage ColdStartV13.VisitLengthEnds ColdStartV13.VisitLengthDensity
open scoped ENNReal
noncomputable section
variable {d:ℕ}

theorem each : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤) (step:ℕ) (Ipos:ℝ≥0∞)
    {t₀:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2))
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H),
    actualAvg C step Λ (contribution C Λ i a ζ)≤
      onePolynomial C*ENNReal.ofReal C.a*manuscriptT C step Λ ν Ipos :=by
  obtain ⟨Amin,HA⟩:=VisitImpulseLocalClockAvFinal.actual
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL step Ipos t₀ ht₀ i a ζ
  let T:=manuscriptT C step Λ ν Ipos
  let ε:=Precision.ε₀ C.A C.k
  let E:=ENNReal.ofReal ε^2
  let P:=pricePolynomial C.q⁻¹
  let S:=ENNReal.ofReal C.a
  let W:=ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*ClockScheduledHstarPrice.Data.excess Λ ν
  have hε : ENNReal.ofReal ((base C)⁻¹^2)=E:=by
    unfold E ε
    rw [VisitCoefficientInitialFitOrigin.actual_epsilon,
      ENNReal.ofReal_pow (show 0≤(base C)⁻¹ from by unfold base; positivity)]
  have hA₀:=HA C hA Λ ν hKL step Ipos ht₀ i a ζ
  dsimp only at hA₀
  rw [hε] at hA₀
  have hOpen:C.maximum step Λ+W+E≤T:=by
    change C.maximum step Λ+W+E≤((C.maximum step Λ+Ipos)+W)+E
    exact add_le_add (add_le_add (self_le_add_right _ _) le_rfl) le_rfl
  have hTail:W+E≤T:=by
    change W+E≤((C.maximum step Λ+Ipos)+W)+E
    exact add_le_add (self_le_add_left _ _) le_rfl
  have hP:bill C step Λ ν Ipos=P*T:=rfl
  have hnonneg:0≤poly C:=by
    unfold poly bareP matrixP cap
    have hq:=C.frame.q_pos
    positivity
  have hFixed:fixedBudget C step Λ ν Ipos=2*(P+1+4*ENNReal.ofReal (poly C)*P)*S*T:=by
    unfold fixedBudget endBudget VisitImpulseLocalClockEndControl.budget
    rw [hP,hε,ENNReal.ofReal_mul hnonneg]
    change 2*(S*(P*T)+(S*T+4*(ENNReal.ofReal (poly C)*S)*(P*T)))=_
    ring
  apply hA₀.trans
  rw [hFixed]
  have hB:=VisitImpulseLocalAvTailAbsorb.actual C Λ ν
  let A:=ENNReal.ofReal (hi*5529600*Real.exp 1)
  calc
    _≤ (2+ENNReal.ofReal (3*cap C))*S*T+
        (ENNReal.ofReal (cutoffConstant C.L)*(2*(P+1+4*ENNReal.ofReal (poly C)*P)*S*T)+
          A*S*T) :=
      add_le_add (mul_le_mul' le_rfl hOpen)
        (add_le_add le_rfl (hB.trans (mul_le_mul' le_rfl hTail)))
    _=_:=by unfold onePolynomial A P S T; ring

theorem manuscript : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤) (step:ℕ) (Ipos:ℝ≥0∞)
    {t₀:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2)) (ζ:Reduction C.p C.H),
    actualAvg C step Λ (fun s x p=>ENNReal.ofReal |selectedSigned C Λ ζ s x p|)≤
      ENNReal.ofReal (4*C.q⁻¹^4)*onePolynomial C*ENNReal.ofReal C.a*manuscriptT C step Λ ν Ipos :=by
  obtain ⟨Amin,HA⟩:=each
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL step Ipos t₀ ht₀ ζ
  let B:=onePolynomial C*ENNReal.ofReal C.a*manuscriptT C step Λ ν Ipos
  refine (VisitImpulseLocalClockAvSelection.exact_bound C step Λ ζ).trans ?_
  calc
    _≤∑_j:Selected C,B:=Finset.sum_le_sum (fun j _=>HA C hA Λ ν hKL step Ipos ht₀ j.1 j.2 ζ)
    _ = (Fintype.card (Selected C):ℝ≥0∞)*B:=by simp [nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (4*C.q⁻¹^4)*B:=mul_le_mul' (count C) le_rfl
    _ = _ :=by unfold B; ring

end
end ColdStartV13.VisitImpulseLocalClockActualSelected
#print axioms ColdStartV13.VisitImpulseLocalClockActualSelected.each
#print axioms ColdStartV13.VisitImpulseLocalClockActualSelected.manuscript
