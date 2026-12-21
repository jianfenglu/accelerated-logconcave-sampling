import ColdStartV13.VisitCoefficientNativeZeroGaussian
import ColdStartV13.VisitCoefficientZeroCollapse

/-! The actual Φ⁰ (`term=false`) origin and fixed-precision caps needed
for the entropy hhat–Δ price. Reuses the original native Gaussian-fit
donor and the same finite-p terminal coefficient estimate. -/
namespace ColdStartV13.VisitImpulseNativeHhatOriginPrice
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalZeroFibre
open scoped ENNReal
noncomputable section

theorem origin : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d) (_hA : Amin ≤ C.A)
    (Λ : Measure (Space d × Space d)) [IsProbabilityMeasure Λ] (x : Space d)
    {t₀ : ℝ} (_ht₀ : t₀ ∈ Icc (0 : ℝ) (1/2)) (u : C.ClockChoice)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (f : Field)
    {s p : ℝ} (_hs : s ∈ Ioc (0 : ℝ) (1/16)) (_hp : 10 ≤ p),
    energy C u i a false f Λ ζ 0 s x p ≤ ENNReal.ofReal ((base C)⁻¹^4) := by
  obtain ⟨Amin,HA⟩ := VisitCoefficientNativeZeroGaussian.actual 4
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ x t₀ ht₀ u i a ζ f s p hs hp
  exact VisitCoefficientZeroCollapse.local_input_cap C ht₀ u Λ x i a false f ζ hs hp
    (ENNReal.ofReal ((base C)⁻¹^4)) (fun y => by
      have h := HA C hA u i a false y
      cases f
      · exact h.1
      · exact h.2.1
      · exact h.2.2)

end
end ColdStartV13.VisitImpulseNativeHhatOriginPrice
#print axioms ColdStartV13.VisitImpulseNativeHhatOriginPrice.origin
