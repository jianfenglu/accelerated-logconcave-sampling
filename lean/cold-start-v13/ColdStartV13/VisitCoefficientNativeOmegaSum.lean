import ColdStartV13.VisitCoefficientNativeOmegaTonelli

namespace ColdStartV13.VisitCoefficientNativeOmegaSum
open Set Finset Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitCoefficientOmegaResidual (avg)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen clip_eq survival_support swap)
open scoped ENNReal
noncomputable section
variable {d : ℕ} {I : Type*} [Fintype I]
local notation "X" => Space d
local notation "T" => ℝ×(X×ℝ)

/-- The reordered finite bank on the same actual Ω, with no exchange
of the retained conditional and precision until source measurability
has been proved. It fuses sum and integral, not probability measures. -/
theorem sum_avg (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (F : I→ℝ→X→ℝ→ℝ≥0∞) (hF : ∀i,Measurable
      (fun z : T=>F i (clipLen z.1) z.2.1 (max 10 z.2.2))) :
    (∫⁻ s,∫⁻ p,∑i,∫⁻ x,F i (clipLen s) x (max 10 p) ∂Λ.fst
      ∂bracketMeasure C.L ∂ClockSurvivalTablePrice.survivalMeasure d step)=
       ∑ i,avg C step Λ (F i) := by
  let ρ := bracketMeasure C.L
  let η := ClockSurvivalTablePrice.survivalMeasure d step
  let : SFinite ρ := by unfold ρ bracketMeasure;infer_instance
  let G := fun i (v : ℝ×ℝ)=>∫⁻ x,F i (clipLen v.1) x (max 10 v.2) ∂Λ.fst
  have hG (i) : Measurable (G i) := by
    let R : (ℝ×ℝ)×X→T := fun z=>(z.1.1,(z.2,z.1.2))
    have hR : Measurable R := (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact ((hF i).comp hR).lintegral_prod_right'
  have hSection (i) (s : ℝ) : Measurable (fun p : ℝ=>G i (s,p)) :=
    (hG i).comp (measurable_const.prodMk measurable_id)
  have hInner (i) : Measurable (fun s : ℝ=>∫⁻ p,G i (s,p) ∂ρ) := (hG i).lintegral_prod_right'
  change (∫⁻ s,∫⁻ p,∑ i,G i (s,p) ∂ρ ∂η)=_
  calc
    _=(∫⁻ s,∑ i,∫⁻ p,G i (s,p) ∂ρ ∂η) := by
      apply lintegral_congr
      intro s
      exact lintegral_finsetSum (Finset.univ : Finset I) (f:=fun i p=>G i (s,p))
        (fun i _=>hSection i s)
    _=∑ i,∫⁻ s,∫⁻ p,G i (s,p) ∂ρ ∂η :=
      lintegral_finsetSum (Finset.univ : Finset I) (f:=fun i s=>∫⁻ p,G i (s,p) ∂ρ)
        (fun i _=>hInner i)
    _=_ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [swap C step Λ (F i) (hF i)]
      apply lintegral_congr_ae
      filter_upwards [survival_support d step] with s hs
      simp only [G,clip_eq hs,ρ]

/-- Integrate the pointwise same-chart price on the actual original
survival and precision measures. The constant is finite and the
integrand's domination only has to hold on the two original supports. -/
theorem pull (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (F : I→ℝ→X→ℝ→ℝ≥0∞) (hF : ∀i,Measurable
      (fun z : T=>F i (clipLen z.1) z.2.1 (max 10 z.2.2))) (V : ℝ→ℝ→ℝ≥0∞)
    (P : ℝ≥0∞) (hP : P≠⊤)
    (hBound : ∀ s∈Icc (0:ℝ) (1/16),∀ᵐ p ∂bracketMeasure C.L,
      V s (max 10 p)≤P*(∑i,∫⁻ x,F i s x (max 10 p) ∂Λ.fst)) :
    (∫⁻ s,∫⁻ p,V s (max 10 p) ∂bracketMeasure C.L ∂ClockSurvivalTablePrice.survivalMeasure d step)≤
      P*(∑ i,avg C step Λ (F i)) := by
  rw [←sum_avg C step Λ F hF,←lintegral_const_mul' P _ hP]
  apply lintegral_mono_ae
  filter_upwards [survival_support d step] with s hs
  rw [←lintegral_const_mul' P _ hP]
  apply lintegral_mono_ae
  filter_upwards [hBound s hs] with p hp
  simpa only [clip_eq hs] using hp

end
end ColdStartV13.VisitCoefficientNativeOmegaSum
#print axioms ColdStartV13.VisitCoefficientNativeOmegaSum.sum_avg
#print axioms ColdStartV13.VisitCoefficientNativeOmegaSum.pull
