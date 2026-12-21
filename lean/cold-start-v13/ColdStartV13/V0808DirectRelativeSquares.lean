import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectTapeFields
import ColdStartV13.V0808DirectSquareHalfClock
import ColdStartV13.V0808DirectPhysicalRowSquares
/-! The true continuous initial clock receives both native physical
square prices on one actual time/length/phase/precision/tape law. -/
namespace ColdStartV13.V0808DirectRelativeSquares
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.V0808DirectNativeKernel
open ColdStartV13.V0808DirectLeafAverage (actualAvg)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.V0808DirectNativeWindow (Tape Shared)
open ColdStartV13.V0808DirectPhysicalBorel
open ColdStartV13.V0808DirectTapeFields
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.V0808DirectPhysicalSquarePrice (scoreEnergy deltaEnergy)
open ColdStartV13.VisitTerminalCharts (clip_eq)

open ColdStartV13.VisitLengthDensity ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

theorem lag (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) (hM : Shared C step Λ ζ M) :
    (∫⁻ y,lagSq C (render C Λ ζ y) ∂M) ≤ ∫⁻ t in I,actualAvg C step Λ (scoreEnergy C t Λ ζ) := by
  have hm : Measurable (fun y=>lagSq C (render C Λ ζ y)) :=
    (lag_meas C).norm.pow_const 2 |>.ennreal_ofReal |>.comp (render_meas C Λ ζ)
  rw [hM _ hm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
  unfold actualAvg
  apply lintegral_mono_ae
  filter_upwards [length_support d step] with r hr
  apply lintegral_mono; intro x
  apply lintegral_mono; intro w
  let u : Param d := ((r,x),w)
  have hR : s u=r := clip_eq hr
  change (∫⁻ y,lagSq C (render C Λ ζ ((t,u),y))
      ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β u) (e C ζ u)) (β u)).fst)≤_
  simp only [lagSq,render,clipped,clipClock_eq ht,e,hR]
  exact (V0808DirectPhysicalRowSquares.energies C ht Λ ζ r x
    (p:=max 10 w) (le_max_left _ _)).1

theorem delta (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) (hM : Shared C step Λ ζ M) :
    (∫⁻ y,deltaSq C (render C Λ ζ y) ∂M) ≤ ∫⁻ t in I,actualAvg C step Λ (deltaEnergy C t Λ ζ) := by
  have hm : Measurable (fun y=>deltaSq C (render C Λ ζ y)) :=
    (delta_meas C).norm.pow_const 2 |>.ennreal_ofReal |>.comp (render_meas C Λ ζ)
  rw [hM _ hm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
  unfold actualAvg
  apply lintegral_mono_ae
  filter_upwards [length_support d step] with r hr
  apply lintegral_mono; intro x
  apply lintegral_mono; intro w
  let u : Param d := ((r,x),w)
  have hR : s u=r := clip_eq hr
  change (∫⁻ y,deltaSq C (render C Λ ζ ((t,u),y))
      ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β u) (e C ζ u)) (β u)).fst)≤_
  simp only [deltaSq,render,clipped,clipClock_eq ht,e,hR]
  exact (V0808DirectPhysicalRowSquares.energies C ht Λ ζ r x
    (p:=max 10 w) (le_max_left _ _)).2.le

/-- No unknown absolute initial budget. The true positive-length perturbation is
charged to the two actual zero-length energies and the original manuscript bill. -/
theorem actual (C : Data d) (step : ℕ) (u : C.ClockChoice) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H)
    (M : Measure (Tape C)) (hM : Shared C step Λ ζ M) :
    let S := ∫⁻t in I,actualAvg C step Λ (fun _=>scoreEnergy C t Λ ζ 0)
    let D := ∫⁻t in I,actualAvg C step Λ (fun _=>deltaEnergy C t Λ ζ 0)
    let A := ENNReal.ofReal (1/2:ℝ)*
      (ENNReal.ofReal (V0808DirectPhysicalSquarePrice.poly C*C.a)*bill C step Λ ν Ipos)
    (∫⁻y,pertSq C (render C Λ ζ y) ∂M)≤2*((2*S+A)+(2*D+A)) := by
  intro S D A
  obtain ⟨hs,hd⟩ := V0808DirectSquareHalfClock.actual C step u Λ ν hKL Ipos ζ
  have hLag := (lag C step Λ ζ M hM).trans hs
  have hDelta := (delta C step Λ ζ M hM).trans hd
  let f := fun y=>lagSq C (render C Λ ζ y)
  let g := fun y=>deltaSq C (render C Λ ζ y)
  have hf : Measurable f := (lag_meas C).norm.pow_const 2 |>.ennreal_ofReal |>.comp (render_meas C Λ ζ)
  have hg : Measurable g := (delta_meas C).norm.pow_const 2 |>.ennreal_ofReal |>.comp (render_meas C Λ ζ)
  calc
    _ ≤ ∫⁻ y,2*(f y+g y) ∂M := lintegral_mono (fun y=>perturbation_bound C (render C Λ ζ y))
    _ = 2*((∫⁻ y,f y ∂M)+(∫⁻ y,g y ∂M)) := by
      have hfg : Measurable (fun y=>f y+g y) := hf.add hg
      exact (lintegral_const_mul (μ:=M) (2:ℝ≥0∞) hfg).trans
        (congrArg (fun b : ℝ≥0∞=>2*b) (lintegral_add_left (μ:=M) hf g))
    _ ≤ 2*((2*S+A)+(2*D+A)) := mul_le_mul_right (add_le_add hLag hDelta) _

end
end ColdStartV13.V0808DirectRelativeSquares
#assert_standard_axioms ColdStartV13.V0808DirectRelativeSquares.lag
#print axioms ColdStartV13.V0808DirectRelativeSquares.lag
#assert_standard_axioms ColdStartV13.V0808DirectRelativeSquares.delta
#print axioms ColdStartV13.V0808DirectRelativeSquares.delta
#assert_standard_axioms ColdStartV13.V0808DirectRelativeSquares.actual
#print axioms ColdStartV13.V0808DirectRelativeSquares.actual
