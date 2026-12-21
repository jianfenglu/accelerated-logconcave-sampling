import ColdStartV13.VisitCoefficientOrderedCharge
import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitTerminalPhaseBudget
namespace ColdStartV13.VisitCoefficientOmegaResidual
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

open ColdStartV13.VisitCoefficientOrderedCharge
open ColdStartV13.VisitCoefficientPrecisionCeiling ColdStartV13.KineticPhaseEntropyBudget
open ColdStartV13.TauCetiPort

theorem fibre_finite (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) : ∀ᵐ x ∂Λ.fst,klDiv (Λ.condKernel x) (stdGaussian X)≠⊤ := by
  let K := fun x=>klDiv (Λ.condKernel x) (stdGaussian X)
  have hm : Measurable K := by simpa only [K,Kernel.const_apply] using Kernel.measurable_klDiv Λ.condKernel (Kernel.const X (stdGaussian X))
  have hI : (∫⁻ x,K x ∂Λ.fst)=klDiv Λ (Λ.fst.prod (stdGaussian X)) := by
    have he := klDiv_compProd_right (μ:=Λ.fst) (κ:=Λ.condKernel) (η:=Kernel.const X (stdGaussian X))
    rw [Λ.disintegrate Λ.condKernel,Measure.compProd_const] at he
    simpa only [K,Kernel.const_apply] using he.symm
  exact (ae_lt_top hm (hI.symm ▸ (phase_conditional_entropy_eq Λ ν (stdGaussian X) hKL).2.1)).mono (fun _ h=>h.ne)

def avg (C : Data d) (step : ℕ) (Λ : Measure (X×X)) (F : ℝ→X→ℝ→ℝ≥0∞) :=
  ∫⁻ s,(∫⁻ x,∫⁻ p,F s x (max 10 p) ∂bracketMeasure C.L ∂Λ.fst) ∂ClockSurvivalTablePrice.survivalMeasure d step

theorem primitive_meas (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) :
    Measurable (fun a : (ℝ×X)×ℝ=>∫⁻ r in Ioo (0:ℝ) a.1.1,billRows C t u (Λ.condKernel a.1.2) a.1.2 ζ
      (clip (1/16) r) (max 10 a.2)) := by
  let A := (ℝ×X)×ℝ
  let g := fun (w : A×ℝ)=>billRows C t u (Λ.condKernel w.1.1.2) w.1.1.2 ζ (clip (1/16) w.2) (max 10 w.1.2)
  let S := {w : A×ℝ | (0:ℝ)<w.2 ∧ w.2<w.1.1.1}
  have hs : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((measurable_fst.comp measurable_fst).comp measurable_fst))
  have hg : Measurable g := initial_meas C ht u Λ _ ((measurable_snd.comp measurable_fst).comp measurable_fst)
    ζ Prod.snd _ measurable_snd (measurable_snd.comp measurable_fst)
  have hh := (hg.indicator hs).lintegral_prod_right' (ν:=volume)
  convert! hh using 1
  funext a
  rw [←lintegral_indicator measurableSet_Ioo]
  rfl

theorem affine {A B D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) [SFinite ν] (ρ : Measure D) [SFinite ρ]
    (F G W : A→B→D→ℝ≥0∞) (hW : Measurable (fun r : (A×B)×D=>W r.1.1 r.1.2 r.2)) (K : ℝ≥0∞) :
    (∀ᵐ s ∂μ,∀ᵐ x ∂ν,∀ᵐ p ∂ρ,F s x p≤2*G s x p+K*W s x p) →
    (∫⁻ s,∫⁻ x,∫⁻ p,F s x p ∂ρ ∂ν ∂μ) ≤ 2*(∫⁻ s,∫⁻ x,∫⁻ p,G s x p ∂ρ ∂ν ∂μ)+
      K*(∫⁻ s,∫⁻ x,∫⁻ p,W s x p ∂ρ ∂ν ∂μ) := by
  intro h
  have h₁ := hW.lintegral_prod_right' (ν:=ρ)
  have h₂ := h₁.lintegral_prod_right' (ν:=ν)
  have split {V : Type} [MeasurableSpace V] (m : Measure V) (A B : V→ℝ≥0∞) (hm : Measurable B) :
      (∫⁻ y,2*A y+K*B y ∂m)=2*(∫⁻ y,A y ∂m)+K*∫⁻ y,B y ∂m := by
    rw [lintegral_add_right _ (g:=fun y=>K*B y) (measurable_const.mul hm),lintegral_const_mul' 2 A (by norm_num),lintegral_const_mul K hm]
  apply le_trans _ (le_of_eq (split μ _ _ h₂))
  apply lintegral_mono_ae
  filter_upwards [h] with s hs
  apply le_trans _ (le_of_eq (split ν _ _ (h₁.comp (measurable_const.prodMk measurable_id))))
  apply lintegral_mono_ae
  filter_upwards [hs] with x hx
  exact (lintegral_mono_ae hx).trans_eq (split ρ _ _ (hW.comp ((measurable_const (a:=(s,x))).prodMk measurable_id)))

theorem supportP (C : Data d) : ∀ᵐ p ∂bracketMeasure C.L,p∈Ioc (10:ℝ) (endPoint C.L) := by
  unfold bracketMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

theorem initial (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H)
    (F G : ℝ→X→ℝ→ℝ≥0∞) (K : ℝ≥0∞)
    (h : ∀ s∈Icc (0:ℝ) (1/16),∀x,klDiv (Λ.condKernel x) (stdGaussian X)≠⊤ →
      ∀p∈Ioc (10:ℝ) (endPoint C.L),F s x p ≤2*G s x p+K*
      (∫⁻ r in Ioo (0:ℝ) s,billRows C t u (Λ.condKernel x) x ζ (clip (1/16) r) p)) :
    avg C step Λ F≤2*avg C step Λ G+K*(ENNReal.ofReal hi*bill C step Λ ν Ipos) := by
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure;infer_instance
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_right (initial_charge_ordered C step ht u Λ ν hKL Ipos ζ) K))
  apply affine _ _ _ _ _ _ (primitive_meas C ht u Λ ζ) K
  filter_upwards [support d step] with s hs
  filter_upwards [fibre_finite Λ ν hKL] with x hx
  filter_upwards [supportP C] with p hp
  simpa only [max_eq_right hp.1.le] using h s hs x hx p hp
end
end ColdStartV13.VisitCoefficientOmegaResidual
#print axioms ColdStartV13.VisitCoefficientOmegaResidual.affine
#print axioms ColdStartV13.VisitCoefficientOmegaResidual.initial
