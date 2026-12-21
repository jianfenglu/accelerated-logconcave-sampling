import ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import ColdStartV13.VisitCoefficientIntegratedTable
import ColdStartV13.VisitCoefficientNativeOmegaTonelli

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaW
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed take wide_integral)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (markRow)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitCoefficientWeightedTable (weighted initial_meas billRows history)
open ColdStartV13.VisitCoefficientIntegratedTable (hist)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen survival_support swap)
open ColdStartV13.VisitCoefficientOmegaResidual (avg)
open ColdStartV13.VisitCoefficientOmegaPrice (table bill)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- The actual fixed-s chart law, the wide physical H* read and the
strict native table row are integrated at the very same precision. -/
theorem at_length (C : Data d) (H : C.H=h+1) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Measurable E)
    (P : ℝ≥0∞) (hP : P≠⊤) (G : State d (M C.p h)→ℝ≥0∞) (hG : Measurable G)
    (hW : ∀ᵐ x ∂Λ.fst,∀ y : ArraySpace (Total C.p C.H+1) d,
      G (E (take H (x,y)))≤P*weighted t (fun j=>markRow C t u (Λ.condKernel x) x ζ s p j y)) :
    (∫⁻ y,G y ∂observed Λ ζ s p H E)≤P*(∫⁻ x,billRows C t u (Λ.condKernel x) x ζ s p ∂Λ.fst) := by
  rw [wide_integral Λ ζ s p H E hE G hG,←lintegral_const_mul' P _ hP]
  apply lintegral_mono_ae
  filter_upwards [hW] with x hx
  refine (lintegral_mono hx).trans ?_
  rw [lintegral_const_mul' P _ hP]
  exact mul_le_mul' le_rfl (VisitStackAuxiliaryFixedLengthHstarPayoff.actual C ht u
    (Λ.condKernel x) x ζ hs hp)

/-- Exact Ω transfer to the existing physical full H* budget. The W
field is not part of the table and no chart is re-selected; the one
input hW is the deterministic physical operator estimate after the
literal kept-input/read identification. -/
theorem actual (C : Data d) (H : C.H=h+1) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Measurable E)
    (P : ℝ≥0∞) (hP : P≠⊤) (G : ℝ→ℝ→State d (M C.p h)→ℝ≥0∞)
    (hG : ∀ s∈Icc (0:ℝ) (1/16),∀ p,10≤p→Measurable (G s p))
    (hW : ∀ s∈Icc (0:ℝ) (1/16),∀ p,10≤p→
      ∀ᵐ x ∂Λ.fst,∀ y : ArraySpace (Total C.p C.H+1) d,
        G s p (E (take H (x,y)))≤P*weighted t (fun j=>markRow C t u (Λ.condKernel x) x ζ s p j y)) :
    (∫⁻ s,∫⁻ p,∫⁻ y,G s (max 10 p) y ∂observed Λ ζ s (max 10 p) H E
      ∂bracketMeasure C.L ∂ClockSurvivalTablePrice.survivalMeasure d step)≤P*bill C step Λ ν Ipos := by
  let F : ℝ→X→ℝ→ℝ≥0∞ := fun s x p=>billRows C t u (Λ.condKernel x) x ζ s p
  let A : ℝ×(X×ℝ)→ℝ≥0∞ := fun z=>F (clipLen z.1) z.2.1 (max 10 z.2.2)
  have hClip (s : ℝ) : VisitTerminalCharts.clip (1/16) s=clipLen s := by
    unfold VisitTerminalCharts.clip clipLen
    rw [min_comm s (1/16)]
  have hF : Measurable A := by
    have hm := initial_meas C ht u Λ (fun z : ℝ×(X×ℝ)=>z.2.1) (measurable_fst.comp measurable_snd)
      ζ Prod.fst (fun z=>z.2.2) measurable_fst (measurable_snd.comp measurable_snd)
    simpa only [hClip,A,F] using hm
  have hA := swap C step Λ F hF
  have hOW : (∫⁻ s,∫⁻ p,∫⁻ x,F s x (max 10 p) ∂Λ.fst ∂bracketMeasure C.L
        ∂ClockSurvivalTablePrice.survivalMeasure d step) ≤ bill C step Λ ν Ipos := by
    rw [←hA]
    apply le_trans _ (C.eq_table_price step ht u Λ ν hKL ζ Ipos)
    apply lintegral_mono_ae
    filter_upwards [survival_support d step] with s hs
    exact history C ht u Λ ζ hs
  refine le_trans ?_ (mul_le_mul' le_rfl hOW)
  rw [←lintegral_const_mul' P _ hP]
  apply lintegral_mono_ae
  filter_upwards [survival_support d step] with s hs
  rw [←lintegral_const_mul' P _ hP]
  apply lintegral_mono
  intro p
  exact at_length C H ht u Λ ζ hs (le_max_left _ _) E hE P hP
    (G s (max 10 p)) (hG s hs _ (le_max_left _ _)) (hW s hs _ (le_max_left _ _))

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaW
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaW.at_length
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaW.actual
