import ColdStartV13.VisitImpulseLocalSelectedBudget
import ColdStartV13.VisitImpulseLocalClockOmegaFinal
import ColdStartV13.VisitCoefficientSourceAddresses

/-! The genuine finite set of local clock addresses in the full physical
tree: an interior root and one internal physical output prefix. Each
summand below is the absolute value of its own signed conditional tape
expectation. This lemma does not interchange a sum with an outer
integral before its simultaneous native measurability is shown. -/
namespace ColdStartV13.VisitImpulseLocalClockSelectedSum
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientPrecisionCeiling
open ColdStartV13.VisitImpulseLocalClockOmegaFinal ColdStartV13.VisitImpulseLocalClockFixedPrice
open scoped ENNReal
noncomputable section
variable {d:ℕ}

def embed (C:Data d) : Selected C↪C.Idx where
  toFun w:=prefixAddr C w.1 w.2
  inj' := by
    intro v w h
    simp only [prefixAddr,Option.some.injEq,Prod.mk.injEq,and_true] at h
    exact Prod.ext h.1 h.2

theorem count (C:Data d) :
    (Fintype.card (Selected C):ℝ≥0∞)≤ENNReal.ofReal (4*C.q⁻¹^4):=by
  have hA:1≤C.A:=by have := C.hA; omega
  have hN:(Fintype.card (Selected C))≤4*(C.n^C.k)^4:=
    (Fintype.card_le_of_injective _ (embed C).injective).trans
      (scheduled_count_and_floor hA C.k16 (s:=C.s) rfl).1
  rw [←ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  rw [ClockScheduledHstarPrice.Data.q,Precision.q,inv_inv]
  exact_mod_cast hN

def localBound (C:Data d) (step:ℕ) (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
    (ν:Measure (V (Fin d))) (Ipos:ℝ≥0∞):ℝ≥0∞ :=
  (2+ENNReal.ofReal (3*cap C))*ENNReal.ofReal C.a*
    (C.maximum step Λ+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*ClockScheduledHstarPrice.Data.excess Λ ν+
      ENNReal.ofReal ((base C)⁻¹^2))+fixedBudget C step Λ ν Ipos

set_option maxHeartbeats 300000 in
theorem actual : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤) (step:ℕ) (Ipos:ℝ≥0∞)
    {t₀:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2)) (ζ:Reduction C.p C.H),
    (∑j:Selected C,avg C step Λ (contribution C Λ j.1 j.2 ζ))≤
      ENNReal.ofReal (4*C.q⁻¹^4)*localBound C step Λ ν Ipos:=by
  obtain ⟨Amin,HA⟩:=VisitImpulseLocalClockOmegaFinal.actual
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL step Ipos t₀ ht₀ ζ
  let B:=localBound C step Λ ν Ipos
  have hRow(j:Selected C):avg C step Λ (contribution C Λ j.1 j.2 ζ)≤B:=
    HA C hA Λ ν hKL step Ipos ht₀ j.1 j.2 ζ
  calc
    _ ≤ ∑_j:Selected C,B := Finset.sum_le_sum (fun j _=>hRow j)
    _ = (Fintype.card (Selected C):ℝ≥0∞)*B := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' (count C) (le_refl B)

end
end ColdStartV13.VisitImpulseLocalClockSelectedSum
#print axioms ColdStartV13.VisitImpulseLocalClockSelectedSum.count
#print axioms ColdStartV13.VisitImpulseLocalClockSelectedSum.actual
