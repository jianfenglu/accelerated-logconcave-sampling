import ColdStartV13.VisitCoefficientOmegaResidual
import ColdStartV13.VisitCoefficientWeightedTable

/-! Averaging a native coefficient-one observable at a fixed actual
local clock. Each invocation may choose a different clock address,
and the resulting common bill is independent of that choice. -/
namespace ColdStartV13.VisitImpulseLocalFixedClockAvg
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.VisitLengthDensity ColdStartV13.ClockScheduledRetainedColumn
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>Space d

theorem actual (C:Data d) (step:ℕ) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] (ν:Measure E) [IsProbabilityMeasure ν]
    (hKL:klDiv Λ (ν.prod (stdGaussian E))≠⊤)
    (Ipos:ℝ≥0∞) (ζ:Reduction C.p C.H) (F:ℝ→E→ℝ→ℝ≥0∞)
    (k:ℝ) (hF:∀s∈Icc (0:ℝ) (1/16),∀ x p,10≤p→
      F s x p≤ENNReal.ofReal k*billRows C t u (Λ.condKernel x) x ζ s p) :
    avg C step Λ F≤ENNReal.ofReal k*bill C step Λ ν Ipos:=by
  let D:=OuterTableColumns.bracketMeasure (C.L:ℝ)
  let K:=ENNReal.ofReal k
  have hK:K≠⊤:=ENNReal.ofReal_ne_top
  have hs₀:∀ᵐ s ∂survivalMeasure d step,s∈Icc (0:ℝ) (1/16) := by
    have hh:∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Icc (0:ℝ) (1/16) :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun _ hs=>⟨hs.1.le,hs.2.le⟩)
    exact (withDensity_absolutelyContinuous _ _).ae_le hh
  unfold avg
  change (∫⁻s,(∫⁻x,∫⁻p,F s x (max 10 p) ∂D ∂Λ.fst) ∂survivalMeasure d step)≤_
  have hS:(∫⁻ s,(∫⁻x,∫⁻p,F s x (max 10 p) ∂D ∂Λ.fst) ∂survivalMeasure d step)≤
      (∫⁻s,K*table C ht u Λ ζ s ∂survivalMeasure d step):=by
    apply lintegral_mono_ae
    filter_upwards [hs₀] with s hs
    calc
      _≤∫⁻x,∫⁻p,K*billRows C t u (Λ.condKernel x) x ζ s (max 10 p) ∂D ∂Λ.fst:=
        lintegral_mono (fun x=>lintegral_mono (fun p=>hF s hs x (max 10 p) (le_max_left _ _)))
      _=K*(∫⁻x,∫⁻p,billRows C t u (Λ.condKernel x) x ζ s (max 10 p) ∂D ∂Λ.fst):=by
        simp_rw [lintegral_const_mul' _ _ hK]
      _≤K*table C ht u Λ ζ s:=mul_le_mul' (le_refl K) (history C ht u Λ ζ hs)
  refine hS.trans ?_
  rw [lintegral_const_mul' _ _ hK]
  exact mul_le_mul' (le_refl K) (C.eq_table_price step ht u Λ ν hKL ζ Ipos)

end
end ColdStartV13.VisitImpulseLocalFixedClockAvg
#print axioms ColdStartV13.VisitImpulseLocalFixedClockAvg.actual
