import ColdStartV13.V0808InitialHeldScheduledCEFace
import ColdStartV13.V0808MixedT4NativeDensityBorelCore

/-! Canonical original chart density on legal precision, and Borel
across the same clipped precision/ambient coordinates. -/
namespace ColdStartV13.V0808MixedT4NativeQ
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open scoped MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space lift adjoint_apply_coord)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitArrayConditioning (ArraySpace)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain spareGain scaledSpare)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity pairDensity_contDiff)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.HeatEquation (gaussian_density_contDiff_pos)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def column (D : Inputs d) (p : ℝ) : Fin (D.count+1)→ℝ :=
  observedColumn (spareCompletion D.retainedColumn) (Fin.last D.count) (precisionGain p)

def f (D : Inputs d) (E : D.Ambient≃D.Ambient) (p : ℝ) : D.Ambient→ℝ :=
  obs E (raw (likelihood D.C D.depth D.ξ D.hist D.step (max 10 p)) (column D (max 10 p)))

theorem joint_f (D : Inputs d) (hξ : 0<D.ξ) (E : D.Ambient≃D.Ambient)
    (hE : ContDiff ℝ 3 E.symm) : Measurable (Function.uncurry (f D E)) := by
  let T := ℝ×D.Ambient
  let p : T→ℝ := fun q=>max 10 q.1
  let k : ℝ→Joint X→ℝ := likelihood D.C D.depth D.ξ D.hist D.step
  let B : T→Fin (D.count+1)→ℝ := fun q=>column D (p q)
  let Z : T→D.Ambient := Prod.snd
  have hp : Measurable p := measurable_const.max measurable_fst
  have hK : Measurable (Function.uncurry k) :=
    (V0808CanonicalOldLikelihood.actual D.C.frame D.depth hξ D.hist D.step).1
  have hB (i : Fin (D.count+1)) : Measurable (fun q=>B q i) := by
    change Measurable (fun q=>observedColumn (spareCompletion D.retainedColumn)
      (Fin.last D.count) (precisionGain (p q)) i)
    exact (V0808MixedT4NativeDensityBorelCore.column_coord _ (Fin.last D.count) i).comp hp
  change Measurable (fun q : T=>obs E (raw (k (p q)) (B q)) (Z q))
  exact V0808MixedT4NativeDensityBorelCore.obs_raw_meas
    (T:=T) (d:=d) (n:=D.count+1) E hE k hK B hB p hp Z measurable_snd

theorem original_f (D : Inputs d) (hξ : 0<D.ξ) (hp' : Function.Injective D.paths)
    {p : ℝ} (hp : 10≤p) (E : D.Ambient≃D.Ambient)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (rp : D.Factor E p) :
    rp.fullDensity=f D E p := by
  let k := likelihood D.C D.depth D.ξ D.hist D.step p
  obtain ⟨hk,hkP,hK⟩ :=
    (V0808CanonicalOldLikelihood.actual D.C.frame D.depth hξ D.hist D.step).2 p hp
  unfold f
  rw [max_eq_right hp]
  exact V0808InitialHeldChosenDensity.actual D.C.frame D.depth hξ D.hist D.step D.H D.nw D.time D.C.p1
    D.g₁ D.g₂ D.paths hp' D.reduction (fun j=>(D.reduction_bounds j).1)
    (fun j=>(D.reduction_bounds j).2) hp k hk hkP hK E hE hEi rp.fullDensity
    rp.fullSmooth.continuous rp.fullPos rp.fullLaw

end
end ColdStartV13.V0808MixedT4NativeQ
#assert_standard_axioms ColdStartV13.V0808MixedT4NativeQ.joint_f
#assert_standard_axioms ColdStartV13.V0808MixedT4NativeQ.original_f
