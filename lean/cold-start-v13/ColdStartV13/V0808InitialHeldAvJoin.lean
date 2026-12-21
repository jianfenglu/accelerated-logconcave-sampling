import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldWeightedAv
import ColdStartV13.V0808DirectHeldFalseSquare
import ColdStartV13.V0808DirectSquareHalfClock

/-! The same native false-position lag on the original x / precision /
compact-tape order. The zero-length lag anchor remains an explicit
integral, not a bound asserted here. The old Fisher contribution is
separate from this false-lag price. -/
namespace ColdStartV13.V0808InitialHeldAvJoin
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.V0808InitialHeldWeightedAv (bracketRead)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.V0808InitialThinFalsePrice (paid)
open ColdStartV13.V0808DirectLeafAverage (actualAvg)
open ColdStartV13.V0808DirectPhysicalSquarePrice (scoreEnergy poly)
open ColdStartV13.VisitCoefficientInitialBareRows (zslot)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

theorem lag (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈I)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] :
    let ζ := zeroLocal C.p C.H
    (∫⁻ s,bracketRead C Λ ζ s
      (fun a=>ENNReal.ofReal (‖paid C t s a.1 a.2.1 a.2.2‖^2)) ∂law d step)≤
      actualAvg C step Λ (scoreEnergy C t Λ ζ) := by
  intro ζ
  unfold actualAvg bracketRead
  apply lintegral_mono
  intro s
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro p
  have hslot : ((0:Fin (Total C.p C.H)).castSucc : Fin (Total C.p C.H+1))=0 :=
    Fin.ext (by simp)
  simpa only [zslot,hslot] using
    V0808DirectHeldFalseSquare.fibre C ht Λ ζ s x (le_max_left (10:ℝ) p)

theorem lag_half (C : Data d) (step : ℕ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) :
    let ζ := zeroLocal C.p C.H
    (∫⁻ t in I,∫⁻ s,bracketRead C Λ ζ s
      (fun a=>ENNReal.ofReal (‖paid C t s a.1 a.2.1 a.2.2‖^2)) ∂law d step)≤
      2*(∫⁻ t in I,actualAvg C step Λ (fun _=>scoreEnergy C t Λ ζ 0))+
        ENNReal.ofReal (1/2:ℝ)*(ENNReal.ofReal (poly C*C.a)*bill C step Λ ν Ipos) := by
  intro ζ
  refine le_trans ?_ (V0808DirectSquareHalfClock.actual C step u Λ ν hKL Ipos ζ).1
  apply lintegral_mono_ae
  exact (ae_restrict_mem measurableSet_Icc).mono (fun _ ht=>lag C step ht Λ)

end
end ColdStartV13.V0808InitialHeldAvJoin
#assert_standard_axioms ColdStartV13.V0808InitialHeldAvJoin.lag
#print axioms ColdStartV13.V0808InitialHeldAvJoin.lag
#assert_standard_axioms ColdStartV13.V0808InitialHeldAvJoin.lag_half
#print axioms ColdStartV13.V0808InitialHeldAvJoin.lag_half
