import ColdStartV13.VisitImpulseNativeHhatLocalPoint
import ColdStartV13.VisitImpulseLocalAvTail
import ColdStartV13.VisitCoefficientOrderedCharge

namespace ColdStartV13.VisitImpulseNativeHhatAvMajorant
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitCoefficientOrderedCharge
open ColdStartV13.VisitImpulseNativeMixedBill ColdStartV13.VisitImpulseNativeHhatFixedLengthCap
open ColdStartV13.VisitImpulseNativeHhatLocalPoint ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitPrecisionAverage ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def Q (C : Data d) (t : ℝ) (u : C.ClockChoice) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (j : Fin (size C.p C.H)) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x,∫⁻ p,W C t u Λ ζ j ((s,x),p) ∂bracketMeasure C.L ∂Λ.fst

theorem Q_meas (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (j : Fin (size C.p C.H)) :
    Measurable (Q C t u Λ ζ j) := by
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure; infer_instance
  exact (W_meas C ht u Λ ζ j).lintegral_prod_right'.lintegral_prod_right'

/-- The measured length majorant is the minimum of an original
Ω-budget upper bound and its independent finite-precision pointwise
tail guard. No joint measurability of the abstract bank costs is used. -/
def envelope (C : Data d) (t : ℝ) (u : C.ClockChoice) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) (ζ : Reduction C.p C.H)
    (j : Fin (size C.p C.H)) (s : ℝ) : ℝ≥0∞ :=
  min (2*width C+mult C*Q C t u Λ ζ j s) (cap C Λ ν)

theorem envelope_meas (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X)
    (ζ : Reduction C.p C.H) (j : Fin (size C.p C.H)) :
    Measurable (envelope C t u Λ ν ζ j) :=
  (measurable_const.add (measurable_const.mul (Q_meas C ht u Λ ζ j))).min measurable_const

theorem budget (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞)
    (ζ : Reduction C.p C.H) (j : Fin (size C.p C.H)) :
    (∫⁻ s,envelope C t u Λ ν ζ j s ∂law d step) ≤
      ENNReal.ofReal (VisitLengthEnds.cutoffConstant C.L)*
          (2*width C+mult C*bill C step Λ ν Ipos)+
        ENNReal.ofReal hi*(ENNReal.ofReal (VisitLengthEnds.tailConstant C.L)*cap C Λ ν) := by
  let F := envelope C t u Λ ν ζ j
  let σ := ClockSurvivalTablePrice.survivalMeasure d step
  have hq : Measurable (Q C t u Λ ζ j) := Q_meas C ht u Λ ζ j
  have hm : Measurable (fun s : ℝ=>mult C*Q C t u Λ ζ j s) := measurable_const.mul hq
  have hΩ : (∫⁻ s,F s ∂σ)≤2*width C+mult C*bill C step Λ ν Ipos := by
    calc
      _≤∫⁻ s,(2*width C+mult C*Q C t u Λ ζ j s) ∂σ :=
        lintegral_mono (fun _=>min_le_left _ _)
      _=(2*width C)*σ univ+mult C*(∫⁻ s,Q C t u Λ ζ j s ∂σ) := by
        rw [lintegral_add_right (μ:=σ) (fun _ : ℝ=>2*width C) hm,lintegral_const,
          lintegral_const_mul _ hq]
      _≤_ := add_le_add ((mul_le_mul' le_rfl (survivalMeasure_mass_le_one d step)).trans_eq
        (mul_one _)) (mul_le_mul' le_rfl (local_charge_ordered C step ht u Λ ν hKL Ipos ζ j))
  apply (VisitImpulseLocalAvTail.actual d step (L:=(C.L:ℝ)) (Nat.cast_nonneg _) F
    (envelope_meas C ht u Λ ν ζ j) (cap C Λ ν) (ae_of_all _ (fun _=>min_le_right _ _))).trans
  exact add_le_add (mul_le_mul' le_rfl hΩ) le_rfl

end
end ColdStartV13.VisitImpulseNativeHhatAvMajorant
#print axioms ColdStartV13.VisitImpulseNativeHhatAvMajorant.budget
