import ColdStartV13.VisitCoefficientIntegratedTable
namespace ColdStartV13.VisitCoefficientOrderedCharge
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.VisitCoefficientScheduledBank ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.VisitTerminalNativeFubini ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.OuterTableColumns
open ColdStartV13.VisitPrecisionAverage ColdStartV13.ClockSurvivalTablePrice ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitCoefficientWeightedTable ColdStartV13.VisitCoefficientPhysicalPath
open InformationTheory
open scoped ENNReal
noncomputable section
variable {T : Type*} [MeasurableSpace T] {d : ℕ}
local notation "X" => Space d

open ColdStartV13.VisitCoefficientIntegratedTable

theorem swap_three {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B)
    [SFinite μ] [SFinite ν] (η : Measure ℝ) [SFinite η] (F : A→B→ℝ→ℝ≥0∞)
    (h : Measurable (fun w : (A×B)×ℝ=>F w.1.1 w.1.2 w.2)) :
    (∫⁻ a,∫⁻ b,∫⁻ θ,F a b θ ∂η ∂ν ∂μ)=(∫⁻ θ,∫⁻ a,∫⁻ b,F a b θ ∂ν ∂μ ∂η) := by
  have h' : Measurable (fun w : (A×ℝ)×B=>F w.1.1 w.2 w.1.2) := h.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd |>.prodMk (measurable_snd.comp measurable_fst))
  have hh : Measurable (fun w : A×ℝ=>∫⁻ b,F w.1 b w.2 ∂ν) := h'.lintegral_prod_right'
  calc
    _ = ∫⁻ a,∫⁻ θ,∫⁻ b,F a b θ ∂ν ∂η ∂μ := by
      apply lintegral_congr;intro a
      exact lintegral_lintegral_swap (h.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
    _ = _ := lintegral_lintegral_swap hh.aemeasurable

theorem local_charge_ordered (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞)
    (ζ : Reduction C.p C.H) (j : Fin (size C.p C.H)) :
    (∫⁻ s,(∫⁻ x,∫⁻ p,(∫⁻ θ in Ioo (0:ℝ) 1,billRows C t u (Λ.condKernel x) x (localChart ζ j θ)
      (clip (1/16) s) (max 10 p)) ∂bracketMeasure C.L ∂Λ.fst) ∂ClockSurvivalTablePrice.survivalMeasure d step)≤bill C step Λ ν Ipos := by
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure;infer_instance
  apply le_trans _ (local_charge C step ht u Λ ν hKL Ipos ζ j)
  apply le_of_eq;apply lintegral_congr;intro s
  apply swap_three
  exact local_meas C ht u Λ (fun a : (X×ℝ)×ℝ=>a.1.1) (measurable_fst.comp measurable_fst) ζ j
    (fun _=>s) Prod.snd (fun a=>a.1.2) measurable_const measurable_snd (measurable_snd.comp measurable_fst)

theorem initial_charge_ordered (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) :
    (∫⁻ s,(∫⁻ x,∫⁻ p,(∫⁻ r in Ioo (0:ℝ) s,billRows C t u (Λ.condKernel x) x ζ
      (clip (1/16) r) (max 10 p)) ∂bracketMeasure C.L ∂Λ.fst) ∂ClockSurvivalTablePrice.survivalMeasure d step)≤
       ENNReal.ofReal hi*bill C step Λ ν Ipos := by
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure;infer_instance
  apply le_trans _ (initial_charge C step ht u Λ ν hKL Ipos ζ)
  apply le_of_eq;apply lintegral_congr;intro s
  apply swap_three
  exact initial_meas C ht u Λ (fun a : (X×ℝ)×ℝ=>a.1.1) (measurable_fst.comp measurable_fst) ζ
    Prod.snd (fun a=>a.1.2) measurable_snd (measurable_snd.comp measurable_fst)
end
end ColdStartV13.VisitCoefficientOrderedCharge
#print axioms ColdStartV13.VisitCoefficientOrderedCharge.local_charge_ordered
#print axioms ColdStartV13.VisitCoefficientOrderedCharge.initial_charge_ordered
