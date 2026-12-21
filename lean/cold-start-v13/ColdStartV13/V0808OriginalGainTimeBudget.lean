import ColdStartV13.V0808DirectFromZeroScalar
import ColdStartV13.V0808InitialHeldOldFisherCanonical
import ColdStartV13.V0808GainMaximumReadback
import ColdStartV13.V0106PreparedAdapters
import ColdStartV13.V0903QuantitativeClockIndex
import ColdStartV13.V0903QuantitativeTailDebit
import ColdStartV13.VisitActualGainTimeAbsorb
import ColdStartV13.QuadratureError

/-! The time-side envelope is charged to literally the same finite
positive-history `T` as the original gain/time bill. The physical phase
is not reindexed: only the exact survival measure is reindexed. -/
namespace ColdStartV13.V0808OriginalGainTimeBudget

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open VisitArrayConditioning (Space)
open ClockScheduledHstarPrice (Data)
open V0106PrefixReceiver (Hist n theta V prior eps h i T M maxExtended alpha)
open KineticActualHistoryAveraging (sourceMomentumEntropy)
open KineticCanonicalFisherHistory (canonicalFisher_nonneg)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open RandomLengthDisintegration (pastKernel pastKernel_eq_frozenPhase pastLengths)
open GibbsCurvature (gibbs scaledPotential scaled_integrable gibbs_integrable_of_mode)
open ModerateInitializationEntropy (heat_potential_density)
open HeatTail (heatLaw)
open V0808InitialHeldOldFisherCanonical (fisher)
open V0808DirectScalarAbsorption (budget)
noncomputable section
variable {d : ℕ}

theorem target (C : Data d) : heatLaw (V0808OldPositionFisher.prior C) 1 = gibbs (V C) := by
  have hi : Integrable (fun x => Real.exp (-scaledPotential C.U C.a x)) volume :=
    scaled_integrable C.pars.1
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
        C.hsc C.hU.continuous C.x₀ C.hmode)
  exact (heat_potential_density hi).2.2

theorem actual (C : Data d) (hist : Hist) (step : ℕ)
    (hOld : h C (step+1) (pastLengths (step+1) hist) ≠ ⊤)
    (hMax : maxExtended C hist (step+1) ≠ ⊤) :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    let ν := heatLaw (V0808OldPositionFisher.prior C) 1
    let Ipos := fisher C (n C) (theta C) hist step
    let B := budget C step Λ ν Ipos
    B ≠ ⊤ ∧ B.toReal = T C hist (step+1) := by
  intro Λ ν Ipos B
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let k := pastLengths (step+1) hist
  let K := sourceMomentumEntropy C.frame (n C) (theta C) (step+1) (gibbs (V C)) k
  have hI : Ipos = ENNReal.ofReal (i C (step+1) k) := rfl
  have hΛ : pastKernel C.frame (n C) (theta C) (step+1) k = Λ :=
    pastKernel_eq_frozenPhase C.frame (n C) (theta C) (step+1) hist
  have hν : ν = gibbs (V C) := target C
  have hK : Data.excess Λ ν = ENNReal.ofReal K := by
    rw [hν, ← hΛ]; rfl
  have hM : C.maximum step Λ = maxExtended C hist (step+1) :=
    V0903QuantitativeClockIndex.maximum C step (step+1) Λ
  have hMfin : C.maximum step Λ ≠ ⊤ := by rw [hM]; exact hMax
  have hIfin : Ipos ≠ ⊤ := by rw [hI]; exact ENNReal.ofReal_ne_top
  have hKfin : Data.excess Λ ν ≠ ⊤ := ENNReal.ofReal_ne_top
  have hMI : C.maximum step Λ + Ipos ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hMfin,hIfin⟩
  have hξK : ENNReal.ofReal (theta C) * Data.excess Λ ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKfin
  have hMIK : C.maximum step Λ + Ipos + ENNReal.ofReal (theta C) * Data.excess Λ ν ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hMI,hξK⟩
  have hεfin : (ENNReal.ofReal (eps C))^2 ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hε : 0 ≤ eps C := (V0903QuantitativeTailDebit.scale C).1.le
  have hIpos : 0 ≤ i C (step+1) k :=
    canonicalFisher_nonneg C.frame (n C) (theta C) (V C) (step+1) k
  have hKpos : 0 ≤ K := V0106PreparedAdapters.momentum_nonneg C (step+1) k hOld
  have hξ : 0 ≤ theta C := V0106PreparedAdapters.theta_nonneg C
  refine ⟨ENNReal.add_ne_top.mpr ⟨hMIK,hεfin⟩,?_⟩
  change (C.maximum step Λ + Ipos + ENNReal.ofReal (theta C) * Data.excess Λ ν +
    (ENNReal.ofReal (eps C))^2).toReal = T C hist (step+1)
  rw [ENNReal.toReal_add hMIK hεfin,ENNReal.toReal_add hMI hξK,ENNReal.toReal_add hMfin hIfin,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hε,ENNReal.toReal_ofReal hξ,
    hI,ENNReal.toReal_ofReal hIpos,hK,ENNReal.toReal_ofReal hKpos,hM]; rfl

theorem stock_nonneg (C : Data d) (hist : Hist) (j : ℕ)
    (hOld : h C j (pastLengths j hist) ≠ ⊤) : 0 ≤ T C hist j := by
  have hM : 0 ≤ M C hist j := ENNReal.toReal_nonneg
  have hi : 0 ≤ i C j (pastLengths j hist) :=
    canonicalFisher_nonneg C.frame (n C) (theta C) (V C) j _
  have hz := V0106PreparedAdapters.weightedMomentum_nonneg C j (pastLengths j hist) hOld
  exact add_nonneg (add_nonneg (add_nonneg hM hi) hz) (sq_nonneg (eps C))

theorem grid_pos (C : Data d) : 0 < VisitController.gridN C.p := by
  have h2 : 2 ≤ (2^C.p : ℕ) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) C.p1
  have h4 : 4 ≤ (2^C.p : ℕ)^2 := Nat.pow_le_pow_left h2 2
  have hOrd := VisitController.order_gridN C.p C.p1
  unfold Quadrature.order at hOrd
  omega

theorem alpha_read (C : Data d) : VisitActualGainTimeAbsorb.scale (VisitController.gridN C.p) = alpha C := rfl

theorem time_mem (C : Data d) (r : V0808GainMaximumReadback.Path C) :
    V0808GainMaximumReadback.t₀ C r ∈ Icc (0:ℝ) (1/2) := by
  rcases r with ⟨t,u,ζ,j⟩
  cases j with
  | none => exact t.property
  | some w =>
    cases w with
    | none =>
      change (1/2:ℝ)∈Icc 0 (1/2)
      exact ⟨by norm_num,le_rfl⟩
    | some v =>
      change Quadrature.node ((2^C.p)^2) v.1.val/2 ∈ Icc (0:ℝ) (1/2)
      have hn := QuadratureError.node_mem_unitInterval ((2^C.p)^2) v.1.val
      exact ⟨by linarith only [hn.1],by linarith only [hn.2]⟩

end
end ColdStartV13.V0808OriginalGainTimeBudget
#assert_standard_axioms ColdStartV13.V0808OriginalGainTimeBudget.target
#assert_standard_axioms ColdStartV13.V0808OriginalGainTimeBudget.actual
#assert_standard_axioms ColdStartV13.V0808OriginalGainTimeBudget.stock_nonneg
#assert_standard_axioms ColdStartV13.V0808OriginalGainTimeBudget.grid_pos
#assert_standard_axioms ColdStartV13.V0808OriginalGainTimeBudget.alpha_read
#assert_standard_axioms ColdStartV13.V0808OriginalGainTimeBudget.time_mem
