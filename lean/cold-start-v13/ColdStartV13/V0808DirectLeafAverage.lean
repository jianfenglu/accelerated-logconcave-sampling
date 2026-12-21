import ColdStartV13.VisitCoefficientOmegaResidual
import ColdStartV13.VisitCoefficientWeightedTable
import ColdStartV13.VisitInitialLengthAvPrimitive
import ColdStartV13.V0808OldBracketL1
import ColdStartV13.StandardAxiomAudit

/-! Actual Av-to-Omega for a positive length primitive. This bypasses
endpoint tail estimates for the initial coefficient increase. -/
namespace ColdStartV13.V0808DirectLeafAverage
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitLengthOmega ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitGaussianDirection
open ColdStartV13.VisitGaussianSupply ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitCoefficientIntegratedTable
open ColdStartV13.VisitCoefficientWeightedTable ColdStartV13.OuterTableColumns
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientOrderedCharge
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitTerminalCharts ColdStartV13.VisitInitialLengthAvPrimitive
open scoped ENNReal
noncomputable section


variable {d : ℕ}
local notation "X" => Space d

def actualAvg (C : Data d) (step : ℕ) (Λ : Measure (X×X)) (F : ℝ→X→ℝ→ℝ≥0∞) :=
  ∫⁻ s,∫⁻ x,∫⁻ p,F s x (max 10 p) ∂bracketMeasure C.L ∂Λ.fst ∂law d step

theorem actual_charge (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) :
    actualAvg C step Λ (fun s x p=>∫⁻ r in Ioo (0:ℝ) s,
      billRows C t u (Λ.condKernel x) x ζ (clip (1/16) r) p)≤bill C step Λ ν Ipos := by
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure;infer_instance
  let k := fun r=>hist C t u Λ ζ (clip (1/16) r)
  have hMeas := initial_meas C ht u Λ (fun a : (ℝ×X)×ℝ=>a.1.2)
    (measurable_snd.comp measurable_fst) ζ (fun a=>a.1.1) Prod.snd
    (measurable_fst.comp measurable_fst) measurable_snd
  have hk : Measurable k := (hMeas.lintegral_prod_right' (ν:=bracketMeasure C.L)).lintegral_prod_right'
    (ν:=Λ.fst)
  let P := VisitLengthDensity.law d step
  let Ω := ClockSurvivalTablePrice.survivalMeasure d step
  let R := fun s : ℝ=>∫⁻ x,∫⁻ p,(∫⁻ r in Ioo (0:ℝ) s,
    billRows C t u (Λ.condKernel x) x ζ (clip (1/16) r) (max 10 p))
      ∂bracketMeasure C.L ∂Λ.fst
  let S := fun s : ℝ=>∫⁻ r in Ioo (0:ℝ) s,k r
  have hRS : R=S := by
    funext s
    change (∫⁻ x,∫⁻ p,(∫⁻ r in Ioo (0:ℝ) s,billRows C t u (Λ.condKernel x) x ζ
      (clip (1/16) r) (max 10 p)) ∂bracketMeasure C.L ∂Λ.fst)=
      ∫⁻ r in Ioo (0:ℝ) s,∫⁻ x,∫⁻ p,billRows C t u (Λ.condKernel x) x ζ
        (clip (1/16) r) (max 10 p) ∂bracketMeasure C.L ∂Λ.fst
    apply swap_three
    exact initial_meas C ht u Λ (fun a : (X×ℝ)×ℝ=>a.1.1) (measurable_fst.comp measurable_fst)
      ζ Prod.snd (fun a=>a.1.2) measurable_snd (measurable_snd.comp measurable_fst)
  have hSO : (∫⁻ s,S s ∂P)=(∫⁻ r,k r ∂Ω) := av_primitive d step k hk
  have hO : (∫⁻ r,k r ∂Ω)≤∫⁻ r,table C ht u Λ ζ r ∂Ω := by
    apply lintegral_mono_ae
    filter_upwards [support d step] with r hr
    simpa only [k,hist,clip_eq hr] using history C ht u Λ ζ hr
  change (∫⁻ s,R s ∂P)≤bill C step Λ ν Ipos
  rw [hRS,hSO]
  exact hO.trans (C.eq_table_price step ht u Λ ν hKL ζ Ipos)

/-- Integrate the genuine fixed-length initial endpoint majorant
directly in Av, charging one survival integral of the actual bill. -/
theorem actual_majorant (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H)
    (F : ℝ→X→ℝ→ℝ≥0∞) (K₀ K : ℝ≥0∞)
    (h : ∀ s∈Icc (0:ℝ) (1/16),∀x,klDiv (Λ.condKernel x) (stdGaussian X)≠⊤ →
      ∀p∈Ioc (10:ℝ) (endPoint C.L),F s x p ≤2*K₀+K*
      (∫⁻ r in Ioo (0:ℝ) s,billRows C t u (Λ.condKernel x) x ζ (clip (1/16) r) p)) :
    actualAvg C step Λ F≤2*K₀+K*bill C step Λ ν Ipos := by
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    V0808OldBracketL1.bracket_probability (by exact_mod_cast C.pars.2.2)
  have haux := actual_charge C step ht u Λ ν hKL Ipos ζ
  unfold actualAvg at haux ⊢
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_right haux K))
  have he : (∫⁻ _ : ℝ,∫⁻ _ : X,∫⁻ _ : ℝ,K₀ ∂bracketMeasure C.L ∂Λ.fst ∂law d step)=K₀ := by simp
  rw [←he]
  apply affine _ _ _ _ _ _ (primitive_meas C ht u Λ ζ) K
  filter_upwards [length_support d step] with s hs
  filter_upwards [fibre_finite Λ ν hKL] with x hx
  filter_upwards [supportP C] with p hp
  simpa only [max_eq_right hp.1.le] using h s hs x hx p hp

#print axioms actual_charge
#print axioms actual_majorant
end
end ColdStartV13.V0808DirectLeafAverage

#assert_standard_axioms ColdStartV13.V0808DirectLeafAverage.actual_charge
#assert_standard_axioms ColdStartV13.V0808DirectLeafAverage.actual_majorant
