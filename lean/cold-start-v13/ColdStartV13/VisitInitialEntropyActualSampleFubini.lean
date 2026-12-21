import ColdStartV13.VisitInitialEntropyActualAverage

namespace ColdStartV13.VisitInitialEntropyActualSampleFubini
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitPrecisionAverage
open ColdStartV13.OuterTableColumns ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.VisitTerminalCharts ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitInitialEntropyActualAverage ColdStartV13.VisitInitialLengthAvPrimitive
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The real Gaussian draw of physical length and the actual
finite precision bracket average can be moved past the true
phase-position integration. No measurability of E is assumed
before its exact factorization through the canonical position law. -/
theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (F : ℝ→X→ℝ→ℝ≥0∞) (E : Realization d→ℝ→ℝ≥0∞)
    (hF : Measurable (fun a : (ℝ×X)×ℝ=>F (clip (1/16) a.1.1) a.1.2 (max 10 a.2)))
    (hE : ∀o p,E o (max 10 p)=∫⁻ x,F (sample step o) x (max 10 p) ∂Λ.fst) :
    (∫⁻ o,∫⁻ p,E o (max 10 p) ∂bracketMeasure C.L ∂baseMeasure d)=actualAvg C step Λ F := by
  let G := fun s x p=>F (clip (1/16) s) x (max 10 p)
  let J := fun s=>∫⁻ x,∫⁻ p,G s x p ∂bracketMeasure C.L ∂Λ.fst
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure;infer_instance
  have hJ : Measurable J := (hF.lintegral_prod_right' (ν:=bracketMeasure C.L)).lintegral_prod_right' (ν:=Λ.fst)
  have hS (o : Realization d) : sample step o ∈ Icc (0:ℝ) (1/16) :=
    VisitGaussianDirection.sampleLength_small (readScalar o step 0) (readScalar o step 1)
  have hEq (o : Realization d) : (∫⁻ p,E o (max 10 p) ∂bracketMeasure C.L)=J (sample step o) := by
    have hH : Measurable (fun a : X×ℝ=>G (sample step o) a.1 a.2) :=
      hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    calc
      _ = ∫⁻ p,∫⁻ x,G (sample step o) x p ∂Λ.fst ∂bracketMeasure C.L := by
        apply lintegral_congr
        intro p
        simpa only [G,clip_eq (hS o)] using hE o p
      _ = J (sample step o) := (lintegral_lintegral_swap hH.aemeasurable).symm
  calc
    _ = ∫⁻ o,J (sample step o) ∂baseMeasure d := lintegral_congr hEq
    _ = ∫⁻ s,J s ∂law d step :=
      (lintegral_map hJ (sample_measurable step)).symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [length_support d step] with s hs
      change s∈Icc (0:ℝ) (1/16) at hs
      simp only [J,G,clip_eq hs]

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyActualSampleFubini
