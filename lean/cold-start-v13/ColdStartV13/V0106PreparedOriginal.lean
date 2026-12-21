import ColdStartV13.V0106NativeHistoryFinite
import ColdStartV13.V0106PreparedAggregate
import ColdStartV13.V0106PreparedPressure
import ColdStartV13.V0106PreparedStockHeat
import ColdStartV13.V0106OriginalTerminalProjection
import ColdStartV13.V0106ProjectionTariffs
import ColdStartV13.VisitGainTimeTableMaximumFinite
import ColdStartV13.V0106SeedEntropy

/-! The existing prepared stock row on the physical common reads. Only
calibration of the exact projection and gain/time price record is an
ordinary explicit downstream input. In particular no post-noise bound,
pressure bound or seed payment is assumed. -/
namespace ColdStartV13.V0106PreparedOriginal
open MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning ClockScheduledHstarPrice GibbsCurvature
open ScheduledComparisonLaw RandomLengthDisintegration KineticActualHistoryAveraging
open V0106PrefixReceiver V0106EndToEndReceiver V0106PreparedAdapters
open KineticLengthHistoryLaw V0106NativeSourceEntropy
open scoped ENNReal
noncomputable section

abbrev calibrated (E : PricesOf) : Prop :=
  ∃ N : ℕ,∀ {d : ℕ} (C : Data d), N≤C.A → admissible C →
    alpha C*(E C).length≤1/16 ∧
      (E C).q*Real.sqrt C.a+6*(E C).gainTime≤1/16777216

private theorem finite_stock {d : ℕ} (C : Data d) (h0 : C.U 0=0) (hm : ∀ x,C.U 0≤C.U x) :
    let _ : IsProbabilityMeasure (prior C) := priorProbability C
    ∀ j,∀ᵐ k ∂pastLaw j, h C j k≠⊤ ∧ pre C j k≠⊤ ∧ ∃hist,pastLengths j hist=k := by
  intro hp j
  obtain ⟨hH,hh⟩ := V0106PreparedAggregate.depth C
  have hθ := (VisitMeanForceManuscriptPressure.parameter_range C).1
  cases j with
  | zero =>
    filter_upwards [realizes_ae 0] with k hhist
    obtain ⟨hist,hr⟩ := hhist
    have hOld : h C 0 k≠⊤ := by
      have hs := V0106SeedEntropy.normalized_seed_finite C h0 hm
      rw [physical_heat_target C] at hs
      change klDiv (pastKernel C.frame (n C) (theta C) 0 k) ((gibbs (V C)).prod (stdGaussian (Space d)))≠⊤
      rw [←hr,pastKernel_eq_frozenPhase]
      exact hs
    exact ⟨hOld,V0106SeedEntropy.seed_preNoise_finite C hh (theta C) h0 hm k,⟨hist,hr⟩⟩
  | succ j =>
    filter_upwards [ae_finite_realizing_history C (n C) hθ j, preNoise_finite_on_history C hH hh hθ j] with k hk hk'
    exact ⟨hk.1,hk',hk.2⟩

private theorem maximum_finite {d : ℕ} (C : Data d) (hist : Hist) (j : ℕ)
    (hOld : h C j (pastLengths j hist)≠⊤) : maxExtended C hist j≠⊤ := by
  let ν := gibbs (V C)
  let : IsProbabilityMeasure ν := targetProbability C
  let Λ := phaseLaw C.frame (n C) (theta C) hist j
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist j).1
  have hP : klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ := by
    change klDiv (pastKernel C.frame (n C) (theta C) j (pastLengths j hist)) (ν.prod (stdGaussian (Space d)))≠⊤ at hOld
    rwa [pastKernel_eq_frozenPhase] at hOld
  exact VisitGainTimeTableMaximumFinite.fin C j Λ ν hP

/-- Use the original common `W` with exact root and force. All five finite and
Bochner receipts are tied to one realized history; no arbitrary choice of the
conditional representative is inserted. -/
theorem from_native (W : ReadsOf) (E : PricesOf)
    (hQ : ∀ {d : ℕ} (C : Data d) hist j,(W C).Q hist j=V0106PreparedAggregate.root C hist j)
    (hF : ∀ {d : ℕ} (C : Data d) j k,(W C).F j k=V0106IndependentKinetic.force C j k)
    (hE : calibrated E) : Prepared W E := by
  obtain ⟨N₁,P₁⟩ := V0106PreparedAggregate.actual W hQ
  obtain ⟨N₂,P₂⟩ := V0106PreparedPressure.actual W hF
  obtain ⟨N₃,P₃⟩ := hE
  refine ⟨max (max N₁ N₂) N₃,?_⟩
  intro d _ C hA ha hp j _
  have h0 := ha.2.2.2.2.1
  have hm := ha.2.2.2.2.2
  have h₁ : N₁≤C.A := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA
  have h₂ : N₂≤C.A := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA
  have h₃ : N₃≤C.A := (le_max_right _ _).trans hA
  obtain ⟨hLen,hTransient⟩ := P₃ C h₃ ha
  filter_upwards [finite_stock C h0 hm j] with k hk
  obtain ⟨hOld,hPre,hist,rfl⟩ := hk
  refine ⟨hist,rfl,?_⟩
  intro _
  have hMax := maximum_finite C hist j hOld
  obtain ⟨hHeat,hReg⟩ := V0106PreparedStockHeat.heat C hist j hPre
  have hAvg := V0106PreparedStockHeat.average C h0 hm hist j hPre
  exact row C (W C) (E C) hist j hOld hPre hMax hHeat hReg hAvg
    (P₁ C h₁ h0 hm hist j hOld hMax) (P₂ C h₂ hist j hOld hMax (weightedMomentum_nonneg C j _ hOld))
    hLen hTransient

/-- Reserved half of the exact transient tariff for the independently proved
V08 coefficient. This optional adapter pays the V09 portion at the original
absolute threshold; it does not create or select the V08 coefficient. -/
theorem calibrate_of_gainSmall (B₀ : ℕ) (gainTime : ∀ {d : ℕ},Data d→ℝ)
    (hGain : ∃ N : ℕ,∀ {d : ℕ} (C : Data d),N≤C.A → admissible C →
      6*gainTime C≤1/33554432) :
    calibrated (V0106OriginalTerminalProjection.prices B₀ gainTime) := by
  obtain ⟨N,H⟩ := V0106ProjectionTariffs.actual B₀ (1/33554432) (by norm_num)
  obtain ⟨N',H'⟩ := hGain
  refine ⟨max N N',?_⟩
  intro d C hA ha
  have ⟨hLen,hQ⟩ := H C ((le_max_left _ _).trans hA)
  have hGain := H' C ((le_max_right _ _).trans hA) ha
  change alpha C*V0903OriginalProjectionAll.polynomialL B₀ C.L≤1/16 ∧
    V0903OriginalProjectionAll.polynomialQ B₀ C.q*Real.sqrt C.a+6*gainTime C≤1/16777216
  constructor <;> linarith only [hLen,hQ,hGain]

/-- The concrete common read record of the final composition. Its terminal
coordinate and native force are the already established ones, not new data. -/
def base : ReadsOf := fun C =>
  ⟨V0106PreparedAggregate.root C,V0106SharedMeasuredEndpoint.delta C,V0106IndependentKinetic.force C⟩

theorem actual (B₀ : ℕ) (gainTime : ∀ {d : ℕ},Data d→ℝ)
    (hE : calibrated (V0106OriginalTerminalProjection.prices B₀ gainTime)) :
    Prepared (V0106OriginalTerminalProjection.reads base)
      (V0106OriginalTerminalProjection.prices B₀ gainTime) :=
  from_native _ _ (by intros; rfl) (by intros; rfl) hE

end
end ColdStartV13.V0106PreparedOriginal
#assert_standard_axioms ColdStartV13.V0106PreparedOriginal.calibrate_of_gainSmall
#assert_standard_axioms ColdStartV13.V0106PreparedOriginal.actual
#print axioms ColdStartV13.V0106PreparedOriginal.actual
