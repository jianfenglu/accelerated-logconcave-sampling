import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0903OriginalProjectionAll
import ColdStartV13.V0106SharedMeasuredEndpoint
import ColdStartV13.V0106EndToEndReceiver
import ColdStartV13.V0903QuantitativeScalarLength
import ColdStartV13.V0903SeedOriginalFullMean

namespace ColdStartV13.V0808OriginalDeltaRead

open Set MeasureTheory ProbabilityTheory Real
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open V0106PrefixReceiver (Hist n p)
open V0106EndToEndReceiver (admissible)
open V0106SharedMeasuredEndpoint (chart chart_native packed_smooth fullPair delta length_interior)
open KineticLengthHistoryLaw (lengthScalarLaw)
open RandomLengthDisintegration (pastLengths)
open VisitLengthDensity (law lo)
open V0903TimeUnitEndpoint (unit)

noncomputable section

private theorem seed_integrable {d : ℕ} (C : Data d) (hist : Hist) :
    Integrable (fullPair C hist 0) lengthScalarLaw := by
  obtain ⟨e,he⟩ := chart_native C
  obtain ⟨de,di⟩ := packed_smooth C e he
  have hFull (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) : fullPair C hist 0 s = 0 := by
    unfold fullPair V0106SharedMeasuredEndpoint.lifted V0106SharedMeasuredEndpoint.observed
    rw [he]
    exact V0903SeedOriginalFullMean.actual C.p1 e de di (unit C.p (n C)) hs C.L
      (V0106SharedMeasuredEndpoint.shiftedTarget C)
  exact (V0903SeedOriginalFullMean.integrated hFull).1

/-- L¹ of the original endpoint on the length law used by the actual
gain/time receiver, including the exact Gaussian entrance. -/
theorem full_integrable :
    ∃ N : ℕ, ∀ {d : ℕ} [Nontrivial (Space d)] (C : Data d), N ≤ C.A → admissible C →
      ∀ hist j, Integrable (fullPair C hist j) (law d j) := by
  obtain ⟨N,_,pr⟩ := V0903OriginalProjectionAll.actual
  refine ⟨N,?_⟩
  intro d _ C hN hOK hist j
  obtain ⟨_,hd,_,_,h0,hmin⟩ := hOK
  rw [V0903QuantitativeScalarLength.actual]
  cases j with
  | zero => exact seed_integrable C hist
  | succ step =>
    obtain ⟨e,he,each⟩ := pr C hN hd h0 hmin
    obtain ⟨k,ck,pk,hD,hA,_,_⟩ := each hist (step+1)
    have hEq := V0106SharedMeasuredEndpoint.positive_match C hist step e he k ck pk hD
    exact hA.congr (Filter.EventuallyEq.symm hEq)

/-- The scalar D used by the gain/time aggregation is the exact endpoint
read in the already checked V01.06 receiver. -/
theorem actual :
    ∃ N : ℕ, ∀ {d : ℕ} [Nontrivial (Space d)] (C : Data d), N ≤ C.A → admissible C →
      ∀ hist j,
        (∫ s, fullPair C hist j s - p C j (pastLengths j hist) ∂law d j) =
          delta C hist j := by
  obtain ⟨N,hInt⟩ := full_integrable
  refine ⟨N,?_⟩
  intro d _ C hN hOK hist j
  have hi := hInt C hN hOK hist j
  rw [V0903QuantitativeScalarLength.actual] at hi ⊢
  rw [integral_sub hi (integrable_const _), delta]
  simp

end
end ColdStartV13.V0808OriginalDeltaRead

#assert_standard_axioms ColdStartV13.V0808OriginalDeltaRead.actual
#print axioms ColdStartV13.V0808OriginalDeltaRead.actual
