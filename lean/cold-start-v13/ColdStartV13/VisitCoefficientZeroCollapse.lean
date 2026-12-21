import ColdStartV13.VisitCoefficientLocalZeroFibre
import ColdStartV13.VisitCoefficientInitialZeroFibre
import ColdStartV13.VisitCoefficientLocalOmega
import ColdStartV13.VisitMixedBracketTail
namespace ColdStartV13.VisitCoefficientZeroCollapse
open Set Finset MeasureTheory Real ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitLengthDensity ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.VisitCoefficientInitialZeroFibre ColdStartV13.VisitCoefficientInitialOmega
open ColdStartV13.VisitInitialLagMarkedEnergy ColdStartV13.VisitRetainedArrayBayes
open InformationTheory
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem avg_cap (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (F : ℝ→X→ℝ→ℝ≥0∞) (K : ℝ≥0∞)
    (h : ∀ s∈Ioc (0:ℝ) (1/16),∀ x p,10≤p→F s x p≤K) : avg C step Λ F ≤ K := by
  let : IsProbabilityMeasure (OuterTableColumns.bracketMeasure (C.L:ℝ)) := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hs₀ : ∀ᵐ s ∂survivalMeasure d step,s∈Ioc (0:ℝ) (1/16) := by
    have hh : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Ioc (0:ℝ) (1/16) :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun _ h=>⟨h.1,h.2.le⟩)
    exact (withDensity_absolutelyContinuous _ _).ae_le hh
  unfold avg
  apply le_trans _ ((mul_le_mul_right (survivalMeasure_mass_le_one d step) K).trans_eq (mul_one K))
  rw [←lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hs₀] with s hs
  apply le_trans _ (show (∫⁻ _ : X,K ∂Λ.fst)=K by simp).le
  apply lintegral_mono
  intro x
  exact (lintegral_mono (fun p : ℝ=>h s hs x (max 10 p) (le_max_left _ _))).trans (by simp)

theorem local_input_cap (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (term : Bool) (f : VisitCoefficientLocalBarePoint.Field) (ζ : Reduction C.p C.H) {s p : ℝ}
    (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p) (K : ℝ≥0∞)
    (h : ∀c : X,(∫⁻ w,∫⁻ g,ENNReal.ofReal (∑k,(gaussianE C u i a term f c w g k)^2) ∂stdGaussian X ∂stdGaussian X)≤K) :
    energy C u i a term f Λ ζ 0 s x p ≤ K := by
  rw [VisitCoefficientLocalZeroFibre.energy_eq C ht u Λ x i a term f ζ hs hp]
  exact (lintegral_mono (fun y=>h _)).trans (by simp)

theorem local_physical (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H)
    (i : Root C.p) (a : Prefix C.p C.H) (term : Bool) (f : VisitCoefficientLocalBarePoint.Field) (K : ℝ≥0∞)
    (h : ∀c : X,(∫⁻ w,∫⁻ g,ENNReal.ofReal (∑k,(gaussianE C u i a term f c w g k)^2) ∂stdGaussian X ∂stdGaussian X)≤K) :
    avg C step Λ (energy C u i a term f Λ ζ 1) ≤ 2*K+
      (4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a))*bill C step Λ ν Ipos := by
  apply (VisitCoefficientLocalOmega.actual C step ht u Λ ν hKL Ipos ζ i a term f).trans
  apply add_le_add _ le_rfl
  exact mul_le_mul_right (avg_cap C step Λ _ K (fun s hs x p hp=>local_input_cap C ht u Λ x i a term f ζ hs hp K h)) 2
theorem initial_score_physical (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (K : ℝ≥0∞)
    (h : ∀ x : X,∀ p,10≤p→scoreEnergy C t Λ ζ 0 x p≤K) :
    avg C step Λ (scoreEnergy C t Λ ζ)≤2*K+
      ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C*C.a)*(ENNReal.ofReal hi*bill C step Λ ν Ipos) := by
  apply (VisitCoefficientInitialOmega.score C step ht u Λ ν hKL Ipos ζ).trans
  apply add_le_add _ le_rfl
  exact mul_le_mul_right (avg_cap C step Λ _ K (fun _ _ x p hp=>h x p hp)) 2

theorem initial_delta_physical (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (K : ℝ≥0∞)
    (h : ∀ x : X,∀ p,10≤p→deltaEnergy C t Λ ζ 0 x p≤K) :
    avg C step Λ (deltaEnergy C t Λ ζ)≤2*K+
      ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C*C.a)*(ENNReal.ofReal hi*bill C step Λ ν Ipos) := by
  apply (VisitCoefficientInitialOmega.delta C step ht u Λ ν hKL Ipos ζ).trans
  apply add_le_add _ le_rfl
  exact mul_le_mul_right (avg_cap C step Λ _ K (fun _ _ x p hp=>h x p hp)) 2
end
end ColdStartV13.VisitCoefficientZeroCollapse
#print axioms ColdStartV13.VisitCoefficientZeroCollapse.local_physical
#print axioms ColdStartV13.VisitCoefficientZeroCollapse.avg_cap
#print axioms ColdStartV13.VisitCoefficientZeroCollapse.local_input_cap
#print axioms ColdStartV13.VisitCoefficientZeroCollapse.initial_score_physical
#print axioms ColdStartV13.VisitCoefficientZeroCollapse.initial_delta_physical

