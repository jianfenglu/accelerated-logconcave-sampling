import ColdStartV13.VisitCoefficientTableSelection
namespace ColdStartV13.VisitCoefficientIntegratedTable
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

def hist (C : Data d) (t : ℝ) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s : ℝ) :=
  ∫⁻ x, ∫⁻ p,billRows C t u (Λ.condKernel x) x ζ s (max 10 p) ∂bracketMeasure C.L ∂Λ.fst

theorem his_local (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (i : Fin (size C.p C.H))
    (s θ : T→ℝ) (hs : Measurable s) (hθ : Measurable θ) :
    Measurable (fun r=>hist C t u Λ (localChart ζ i (θ r)) (clip (1/16) (s r))) := by
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure;infer_instance
  have hh := local_meas C ht u Λ (fun v : (T×X)×ℝ=>v.1.2) (measurable_snd.comp measurable_fst) ζ i
    (fun v=>s v.1.1) (fun v=>θ v.1.1) Prod.snd ((hs.comp measurable_fst).comp measurable_fst)
    ((hθ.comp measurable_fst).comp measurable_fst) measurable_snd
  exact (hh.lintegral_prod_right' (ν:=bracketMeasure C.L)).lintegral_prod_right' (ν:=Λ.fst)

theorem support (d step : ℕ) : ∀ᵐ s ∂ClockSurvivalTablePrice.survivalMeasure d step,s∈Icc (0:ℝ) (1/16) := by
  have hh : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Icc (0:ℝ) (1/16) :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun _ h=>⟨h.1.le,h.2.le⟩)
  exact (withDensity_absolutelyContinuous _ _).ae_le hh

theorem local_charge (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞)
    (ζ : Reduction C.p C.H) (j : Fin (size C.p C.H)) :
    (∫⁻ s,(∫⁻ θ in Ioo (0:ℝ) 1,hist C t u Λ (localChart ζ j θ) (clip (1/16) s)) ∂ClockSurvivalTablePrice.survivalMeasure d step)
      ≤bill C step Λ ν Ipos := by
  let G := fun s θ=> hist C t u Λ (localChart ζ j θ) (clip (1/16) s)
  have hm : Measurable (Function.uncurry G) := his_local C ht u Λ ζ j Prod.fst Prod.snd measurable_fst measurable_snd
  have h := local_interpolation C step ht u Λ ν hKL Ipos ζ j G hm 1
  simp only [ENNReal.coe_one,one_mul] at h
  apply h
  intro θ
  filter_upwards [support d step] with s hs
  have he : localChart ζ j θ=atReduction ζ j ⟨θ,θ.2.1.le,θ.2.2.le⟩ := by
    unfold localChart;congr 1;apply Subtype.ext;exact clip_eq ⟨θ.2.1.le,θ.2.2.le⟩
  simpa only [G,hist,clip_eq hs,he] using history C ht u Λ (localChart ζ j θ) hs

theorem initial_charge (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) :
    (∫⁻ s,(∫⁻ r in Ioo (0:ℝ) s,hist C t u Λ ζ (clip (1/16) r)) ∂ClockSurvivalTablePrice.survivalMeasure d step)
      ≤ENNReal.ofReal hi*bill C step Λ ν Ipos := by
  have h := initial_length C step ht u Λ ν hKL Ipos ζ (fun s=>hist C t u Λ ζ (clip (1/16) s)) 1
  simp only [ENNReal.coe_one,one_mul] at h
  apply h
  filter_upwards [support d step] with s hs
  simpa only [hist,clip_eq hs] using history C ht u Λ ζ hs
end
end ColdStartV13.VisitCoefficientIntegratedTable
#print axioms ColdStartV13.VisitCoefficientIntegratedTable.local_charge
#print axioms ColdStartV13.VisitCoefficientIntegratedTable.initial_charge
