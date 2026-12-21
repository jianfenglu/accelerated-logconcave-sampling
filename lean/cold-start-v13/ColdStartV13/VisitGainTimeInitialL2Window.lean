import ColdStartV13.VisitGainTimeInitialWindowFields

/-! The true continuous initial clock receives both native physical
square prices on one actual time/length/phase/precision/tape law. -/
namespace ColdStartV13.VisitGainTimeInitialL2Window
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitInitialEntropyProductParams
open ColdStartV13.VisitInitialEntropyActualAverage (actualAvg)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.VisitGainTimeInitialWindowMeasure (Tape)
open ColdStartV13.VisitGainTimeInitialDirectBorel
open ColdStartV13.VisitGainTimeInitialWindowFields
open ColdStartV13.VisitGainTimeInitialAvEnergy (polynomial budget)
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitTerminalCharts (clip_eq)
open ColdStartV13.VisitInitialEntropyJointTest (clipClock_eq)
open ColdStartV13.VisitLengthDensity ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

def Shared (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) : Prop :=
  ∀ F : Tape C→ℝ≥0∞, Measurable F →
    (∫⁻ y,F y ∂M)=
      ∫⁻ t in I,∫⁻ r,∫⁻ x,∫⁻ w,
        (let u : Param d := ((r,x),w)
         ∫⁻ y,F ((t,u),y) ∂(sourceRetainedJoint (Λ.condKernel x)
           (axis (β u) (e C ζ u)) (β u)).fst)
        ∂bracketMeasure C.L ∂Λ.fst ∂law d step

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
  exact (VisitGainTimeInitialRootFields.energies C ht Λ ζ r x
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
  exact (VisitGainTimeInitialRootFields.energies C ht Λ ζ r x
    (p:=max 10 w) (le_max_left _ _)).2.le

theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (_i : Root C.p) (_j : Prefix C.p C.H) (step : ℕ)
    (_u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν],
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
    let B := ENNReal.ofReal (1/2:ℝ)*ENNReal.ofReal C.a*polynomial C*budget C step Λ ν Ipos
    ∃ M : Measure (Tape C), Shared C step Λ ζ M ∧
      (∫⁻ y,lagSq C (render C Λ ζ y) ∂M)≤B ∧
      (∫⁻ y,deltaSq C (render C Λ ζ y) ∂M)≤B ∧
      (∫⁻ y,pertSq C (render C Λ ζ y) ∂M)≤4*B := by
  obtain ⟨Amin,hA⟩ := VisitGainTimeInitialAvWindow.actual
  refine ⟨Amin,?_⟩
  intro d C hC i j step u Λ hΛ ν hν hKL Ipos ζ B
  obtain ⟨M,hM⟩ := VisitGainTimeInitialWindowMeasure.actual C step Λ ζ
  obtain ⟨hS,hD⟩ := hA C hC i j step u Λ ν hKL Ipos ζ
  have hLag := (lag C step Λ ζ M hM).trans hS
  have hDelta := (delta C step Λ ζ M hM).trans hD
  refine ⟨M,hM,hLag,hDelta,?_⟩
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
    _ ≤ 2*(B+B) := mul_le_mul_right (add_le_add hLag hDelta) _
    _ = 4*B := by ring

#print axioms lag
#print axioms delta
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialL2Window
