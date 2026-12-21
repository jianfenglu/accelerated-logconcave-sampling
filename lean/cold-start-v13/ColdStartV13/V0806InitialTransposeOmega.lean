import ColdStartV13.V0806InitialTransposeTable
import ColdStartV13.VisitTerminalScheduledBorel
import ColdStartV13.VisitCoefficientScheduledBank
import ColdStartV13.VisitBracketProbability
import ColdStartV13.VisitCoefficientNativeOmegaTonelli

/-! The continuous initial inverse-transpose and frozen-HS cost is charged to
the *same* original retained raw score and survival-clock bank.  Neither the
Gaussian read nor the observed array is sampled a second time. -/
namespace ColdStartV13.V0806InitialTransposeOmega
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.ClockScheduledTableAddresses (Discrete)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (survival_support)
open ColdStartV13.VisitTerminalSourceTable (rowCost)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d
local notation "S" C:max => State d (Total (Data.p C) (Data.H C)+1)

abbrev root (C : Data d) := V0806InitialTransposeSlice.root C
abbrev port (C : Data d) : X→L[ℝ]A C := V0806InitialTransposeSlice.port C
abbrev factor (C : Data d) : ℝ := V0806InitialTransposeSlice.factor C
abbrev cost (C : Data d) (E : S C≃S C) (ζ : Reduction C.p C.H)
    (μ : Measure X) (x : X) (s p : ℝ) {I : Type} [Fintype I]
    (e : OrthonormalBasis I ℝ X) : ℝ≥0∞ :=
  V0806InitialTransposeSlice.cost C E ζ μ x s p e

/-- The original product of conditional centres and bracket precision,
definitionally the same product as `VisitMeanForceSurvivalBudget.phase`. -/
abbrev phase (C : Data d) (Λ : Measure (X×X)) : Measure (X×ℝ) :=
  Λ.fst.prod (bracketMeasure C.L)

/-- The original discrete survival pressure, with no continuous clock
term (the row used for the comparison has time zero). -/
abbrev pressureT (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos : ℝ≥0∞) : ℝ≥0∞ :=
  C.maximum step Λ+Ipos+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
    ENNReal.ofReal (Precision.ε₀ C.A C.k)^2

/-- One and the same physical chart at all precisions, retained lengths,
sampled test vectors, and survival-clock steps. -/
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ∃ E : S C≃S C, (∀ y, E y=chartT C.frame C.p1 (port C) (t,y)) ∧
      ∀ {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ X) (ζ : Reduction C.p C.H),
      (∀ (μ : Measure X) (x : X) (s p : ℝ), cost C E ζ μ x s p e ≤
        ENNReal.ofReal (factor C)*V0806InitialTransposeSlice.charge C ζ μ x s p) ∧
      ∀ (step : ℕ) (_u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
        (ν : Measure X) [IsProbabilityMeasure ν], klDiv Λ (ν.prod (stdGaussian X)) ≠ ⊤ →
        ∀ Ipos : ℝ≥0∞,
        (∫⁻s,∫⁻ h : X×ℝ, cost C E ζ (Λ.condKernel h.1) h.1 s (max 10 h.2) e
          ∂phase C Λ ∂survivalMeasure d step)≤
        ENNReal.ofReal (factor C)*(Data.pricePolynomial C.q⁻¹*pressureT C step Λ ν Ipos) := by
  obtain ⟨E,hE,hNative⟩ := V0806InitialTransposeSlice.actual C ht
  refine ⟨E,hE,?_⟩
  intro I iI e ζ
  let K := ENNReal.ofReal (factor C)
  have hSlice := hNative e ζ
  refine ⟨hSlice,?_⟩
  intro step u Λ iΛ ν iν hKL Ipos
  have h0 : (0:ℝ)∈Icc (0:ℝ) (1/2) := by norm_num
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    VisitBracketProbability.bracket_probability (by exact_mod_cast C.pars.2.2)
  let F := fun (s : ℝ) (j : Discrete C.p C.H) (h : X×ℝ) =>
    rowCost C 0 u (Λ.condKernel h.1) h.1 ζ s (max 10 h.2) (some j)
  have hF {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (j : Discrete C.p C.H) : Measurable (F s j) := by
    let μ : Kernel (X×ℝ) X := Λ.condKernel.comap Prod.fst measurable_fst
    have hj := VisitTerminalScheduledBorel.scheduled_joint C h0 u μ Prod.fst measurable_fst
      (fun _=>ζ) (fun _=>s) (fun h=>max 10 h.2) (fun _=>hs) (fun _=>le_max_left 10 _)
      (measurable_const.max measurable_snd) (fun _=>measurable_const) (some j)
    simpa only [F,μ,Kernel.comap_apply] using hj
  let G := fun (s : ℝ) (h : X×ℝ)=>∑ j,F s j h
  have hG {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) :
      (∫⁻ h,G s h ∂phase C Λ)≤∑ j : Discrete C.p C.H,C.bank h0 u Λ ζ (some j) s := by
    change (∫⁻ h,∑ j,F s j h ∂phase C Λ)≤_
    rw [lintegral_finsetSum Finset.univ (fun j _=>hF hs j)]
    apply Finset.sum_le_sum
    intro j _
    rw [show phase C Λ=Λ.fst.prod (bracketMeasure C.L) from rfl,lintegral_prod _ (hF hs j).aemeasurable]
    exact VisitCoefficientScheduledBank.per_row C h0 u Λ ζ s hs (some j)
  calc
    _ ≤ ∫⁻s,K*(∑ j : Discrete C.p C.H,C.bank h0 u Λ ζ (some j) s) ∂survivalMeasure d step := by
      apply lintegral_mono_ae
      filter_upwards [survival_support d step] with s hs
      calc
        _ ≤ ∫⁻ h,K*G s h ∂phase C Λ := by
          apply lintegral_mono
          intro h
          apply (hSlice (Λ.condKernel h.1) h.1 s (max 10 h.2)).trans
          exact mul_le_mul' le_rfl (V0806InitialTransposeTable.charge C h0 u (Λ.condKernel h.1) h.1 ζ hs
            (le_max_left 10 h.2))
        _ ≤ _ := by
          rw [lintegral_const_mul' _ _ (show K≠⊤ from ENNReal.ofReal_ne_top)]
          exact mul_le_mul' le_rfl (hG hs)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ (show K≠⊤ from ENNReal.ofReal_ne_top)]
      apply mul_le_mul' le_rfl
      simpa only [pressureT,zero_pow (by decide : (2:ℕ)≠0),ENNReal.ofReal_zero,mul_zero,zero_mul,add_zero] using
        C.eq_table_price step h0 u Λ ν hKL ζ Ipos

#print axioms actual
end
end ColdStartV13.V0806InitialTransposeOmega

#assert_standard_axioms ColdStartV13.V0806InitialTransposeOmega.actual
