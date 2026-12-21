import ColdStartV13.VisitImpulseNativeHhatFibreWindow
import ColdStartV13.VisitImpulseNativeHhatOriginPrice
import ColdStartV13.VisitCoefficientOmegaResidual

namespace ColdStartV13.VisitImpulseNativeHhatFibreFinite
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitTerminalCrudeBill
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitCoefficientOmegaResidual
open scoped ENNReal
noncomputable section
variable {d : ℕ}

/-- Finite paid lag at each original fixed clock. This needs neither a
new separately finite weighted bill nor a uniform exceptional position
set over clocks. Conditional KL is used pointwise on its original
almost-everywhere domain. -/
theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d) (_hA : Amin ≤ C.A)
    (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (_hKL : klDiv Λ (ν.prod (stdGaussian (Space d))) ≠ ⊤)
    {t : ℝ} (_ht : t ∈ Icc (0 : ℝ) (1/2)) (u : C.ClockChoice)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s : ℝ} (_hs : s ∈ Ioc (0 : ℝ) (1/16)),
    ∀ᵐ p ∂OuterTableColumns.bracketMeasure C.L, ∀ᵐ x ∂Λ.fst,
      energy C u i a false .lag Λ ζ 1 s x p ≠ ⊤ := by
  obtain ⟨Amin,HA⟩ := VisitImpulseNativeHhatOriginPrice.origin
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL t ht u i a ζ s hs
  filter_upwards [supportP C] with p hp
  filter_upwards [fibre_finite Λ ν hKL] with x hx
  have hE := VisitImpulseNativeHhatFibreWindow.energy C ht u Λ x hx i a ζ hs hp.1.le
    (by linarith only [hp.2]) false .lag
  have hO := HA C hA Λ x ht u i a ζ .lag hs hp.1.le
  have h0 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hO
  have hD := finiteL C (.lag : VisitCoefficientLocalBarePoint.Field)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by norm_num) h0, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) hD) hx⟩) hE

end
end ColdStartV13.VisitImpulseNativeHhatFibreFinite
#print axioms ColdStartV13.VisitImpulseNativeHhatFibreFinite.actual
