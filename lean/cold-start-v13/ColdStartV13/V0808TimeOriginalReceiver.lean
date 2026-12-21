import ColdStartV13.V0808TimeOriginalEnd
import ColdStartV13.VisitControllerWindowFTC

/-! Jensen and the exact factor swap give the bracket-averaged error on
the orientation of the original controller window. No new clock law
is substituted for the sampled length. -/
namespace ColdStartV13.V0808TimeOriginalReceiver
open Set Filter MeasureTheory ProbabilityTheory
open scoped Interval
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw_hasMoment)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.VisitPathComparisonScalar (timeAvg)
open ColdStartV13.VisitControllerWindowFTC (Window onPair)
open ColdStartV13.V0808DirectNativeProject (window)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
open ColdStartV13.V0808DirectScalarAbsorption (budget)
open ColdStartV13.V0808DirectLeadingWindow (written)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.V0808OldPositionFisher (prior)
open ColdStartV13.V0808TimeOriginalMixedWindow (actualError old fisherRead)
noncomputable section
variable {d : ℕ}
local notation "I" => Icc (0:ℝ) (1/2)

def error (D : ColdStartV13.V0808InitialHeldScheduledCEFace.Inputs d) (t s : ℝ) : ℝ :=
  ∫ p,actualError D ((t,s),p) ∂bracketMeasure D.C.L

theorem from_joint (D : ColdStartV13.V0808InitialHeldScheduledCEFace.Inputs d)
    (h : Integrable (actualError D) (window D.C D.step)) :
    Integrable (onPair (error D)) (Window (law d D.step) (1/2)) ∧
    timeAvg (law d D.step) (1/2) (fun t s=>|error D t s|)≤
      ∫ t in I,∫ s,∫ p,|actualError D ((t,s),p)| ∂bracketMeasure D.C.L ∂law d D.step := by
  let μ := (volume : Measure ℝ).restrict I
  let σ := law d D.step
  let ρ := bracketMeasure (D.C.L:ℝ)
  let V := fun z : ℝ×ℝ=>error D z.1 z.2
  let W := fun z : ℝ×ℝ=>∫ p,|actualError D (z,p)| ∂ρ
  let : IsFiniteMeasure μ :=
    ⟨by unfold μ; rw [Measure.restrict_apply_univ,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let : IsProbabilityMeasure ρ := V0808OldBracketL1.bracket_probability (by exact_mod_cast D.C.pars.2.2)
  have hi : Integrable V (μ.prod σ) := h.integral_prod_left
  have hj : Integrable W (μ.prod σ) := h.abs.integral_prod_left
  have hJ (z : ℝ×ℝ) : |V z|≤W z := by
    simpa only [V,W,error,Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ:=ρ) (fun p=>actualError D (z,p)))
  have hS : Integrable (onPair (error D)) (Window σ (1/2)) := by
    unfold Window
    rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc]
    exact (Measure.measurePreserving_swap (μ:=σ) (ν:=μ)).integrable_comp_of_integrable hi
  refine ⟨hS,?_⟩
  calc
    _ = ∫ z,|V z| ∂μ.prod σ := by
      unfold timeAvg
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2),
        MeasureTheory.restrict_Ioc_eq_restrict_Icc]
      exact (integral_prod_symm (fun z : ℝ×ℝ=>|V z|) hi.abs).symm
    _ ≤ ∫ z,W z ∂μ.prod σ := integral_mono hi.abs hj hJ
    _ = _ := integral_prod _ hj

theorem actual :
    ∃ Amin B : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (u : C.ClockChoice)
      (depth : ℕ) (hist : ℕ→ℝ×ℝ) (step time : ℕ),
    let D := canonical C depth hist step time 0 0
    let Λ := old D
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth D.ξ hist (step+1)).1
    let T := budget C step Λ (heatLaw (prior C) 1) (fisherRead D)
    let Star := written C step u Λ (zeroLocal C.p C.H)
    Integrable (onPair (error D)) (Window (law d step) (1/2)) ∧
    timeAvg (law d step) (1/2) (fun t s=>|error D t s|)≤
      V0808TimeOriginalPriceScalars.price (B:ℝ) C.q*Real.sqrt C.a*(T.toReal+Star.toReal) := by
  obtain ⟨A,B,h⟩ := V0808TimeOriginalEnd.actual
  refine ⟨A,B,?_⟩
  intro d C hA i a u depth hist step time D Λ T Star
  obtain ⟨hi,hb⟩ := h C hA i a u depth hist step time
  obtain ⟨hj,hc⟩ := from_joint D hi
  exact ⟨hj,hc.trans hb⟩

end
end ColdStartV13.V0808TimeOriginalReceiver
#assert_standard_axioms ColdStartV13.V0808TimeOriginalReceiver.from_joint
#assert_standard_axioms ColdStartV13.V0808TimeOriginalReceiver.actual
