import ColdStartV13.VisitImpulseLocalClockShapedPrefixMeasure
import ColdStartV13.VisitImpulseLocalClockPrefixAverage
import ColdStartV13.VisitImpulseLocalAvTail
import ColdStartV13.VisitInitialEntropyActualAverage

/-! The true actual sampled-length average of the original local
nonnegative prefix price. The length-density tail uses only its
coarse fixed-length cap, while the surviving mass uses the native
sharp Ω table bound. -/
namespace ColdStartV13.VisitImpulseLocalClockActualPrefix
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.Quadrature ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitImpulseLocalClockNativeParameters ColdStartV13.VisitImpulseLocalClockPrefixAverage
open ColdStartV13.VisitImpulseLocalClockFixedLengthCap
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitLengthEnds ColdStartV13.OuterTableColumns
open ColdStartV13.VisitInitialEntropyActualAverage
open scoped ENNReal
noncomputable section
variable {d:ℕ}

set_option maxHeartbeats 350000 in
theorem cap : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤)
    {t₀:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2)) (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H)
    {s:ℝ} (_hs:s∈Ioc (0:ℝ) (1/16)),
    (∫⁻x,∫⁻p,prefixCost C Λ i a ζ s x (max 10 p) ∂bracketMeasure (C.L:ℝ) ∂Λ.fst)≤bound C Λ ν :=by
  obtain ⟨Amin,HA⟩:=VisitImpulseLocalClockFixedLengthCap.actual
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL t₀ ht₀ i a ζ s hs
  have hs₀:s∈Icc (0:ℝ) (1/16):=⟨hs.1.le,hs.2⟩
  rw [←VisitImpulseLocalClockShapedPrefix.history_eq C Λ i a ζ hs₀]
  refine VisitImpulseLocalClockShapedPrefix.shaped_bound C Λ ν hKL i a ζ hs₀ (bound C Λ ν) ?_
  intro t ht
  rw [VisitImpulseLocalClockShapedPrefix.slice_eq C Λ i a ζ hs₀ t]
  exact HA C hA Λ ν hKL ht₀ ht i a ζ hs

theorem actual : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤) (step:ℕ) (Ipos:ℝ≥0∞)
    {t₀:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2)) (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H),
    actualAvg C step Λ (prefixCost C Λ i a ζ)≤
      ENNReal.ofReal (cutoffConstant C.L)*VisitImpulseLocalClockFixedPrice.fixedBudget C step Λ ν Ipos+
        ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant C.L)*bound C Λ ν) :=by
  obtain ⟨A₁,H₁⟩:=cap
  obtain ⟨A₂,H₂⟩:=VisitImpulseLocalClockPrefixAverage.actual
  refine ⟨max A₁ A₂,?_⟩
  intro d C hA Λ _ ν _ hKL step Ipos t₀ ht₀ i a ζ
  let B:=bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure B:=VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let F:=fun s:ℝ=>∫⁻x,∫⁻p,prefixCost C Λ i a ζ s x (max 10 p) ∂B ∂Λ.fst
  have hF:Measurable F:=((VisitImpulseLocalClockPrefixAverage.meas C Λ i a ζ).lintegral_prod_right'
    (ν:=B)).lintegral_prod_right' (ν:=Λ.fst)
  have hC:∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),F s≤bound C Λ ν:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact H₁ C ((le_max_left _ _).trans hA) Λ ν hKL ht₀ i a ζ ⟨hs.1,hs.2.le⟩
  exact (VisitImpulseLocalAvTail.actual d step (Nat.cast_nonneg C.L) F hF (bound C Λ ν) hC).trans
    (add_le_add (mul_le_mul' le_rfl (H₂ C ((le_max_right _ _).trans hA) Λ ν hKL step Ipos ht₀ i a ζ)) le_rfl)

end
end ColdStartV13.VisitImpulseLocalClockActualPrefix
#print axioms ColdStartV13.VisitImpulseLocalClockActualPrefix.cap
#print axioms ColdStartV13.VisitImpulseLocalClockActualPrefix.actual
