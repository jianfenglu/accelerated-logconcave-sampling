import ColdStartV13.VisitDriverMeasurableCore
import ColdStartV13.VisitScheduledActualOutputCore

/-! Borel readout of the original addressed program, including actual
rank-one conditioning, cache lookup, physical momentum refresh, and leaf
selection. The tape remains an indexed real-valued realization. -/
namespace ColdStartV13.VisitDriverMeasurable
open MeasureTheory Real WithLp
open ColdStartV13.VisitController ColdStartV13.VisitControllerMeasurable
open ColdStartV13.VisitProjectionCache ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitFullArithmeticCore
open ColdStartV13.VisitDecoderArithmeticCore ColdStartV13.VisitScheduledDriver
open ColdStartV13.VisitDriverReadout ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitModerateRunBudget ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitScheduledActualOutput ColdStartV13.Precision
open scoped NNReal
noncomputable section

variable {p d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem normalizedOriginalGradient_measurable {U : Space d→ℝ} {L₀ : ℝ≥0}
    (h : LipschitzWith L₀ (gradient U)) (xstar : Space d) (scale : ℝ) :
    Measurable (fun x => (normalizedOracleRun xstar.ofLp scale (originalGradientCoords U) x).value) := by
  have hRaw : Measurable (originalGradientCoords U) :=
    (WithLp.measurable_ofLp 2 (Vec d)).comp (h.continuous.measurable.comp (WithLp.measurable_toLp 2 (Vec d)))
  simp only [normalizedOracleRun_exact]
  have hArg : Measurable (fun x : Vec d => xstar.ofLp+scale • x) := by fun_prop
  exact measurable_fixed_smul (hRaw.comp hArg) scale

theorem scheduled_validity {U : Space d→ℝ} {L₀ : ℝ≥0}
    (h : LipschitzWith L₀ (gradient U)) (xstar : Space d) {A : ℕ} (hA : 3≤A) (ε κ : ℝ) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let p := s*A
    let k := K/2-1
    let g := fun x => (normalizedOracleRun xstar.ofLp (√(a A K/L₀))
      (originalGradientCoords U) x).value
    (∀ j, Measurable (implementedStep (p:=p) (q A K) (bits A K s) (ξ A K κ) k g j)) ∧
      Measurable (fun z : Space d×Realization d => bareLeaf (p:=p) (q A K) (bits A K s) k g z.1 z.2) := by
  intro s K p k g
  have hcut : A^2≤K := (selected_fit A (size d ε)).1
  have hK : 4≤K := (show 4≤A^2 by nlinarith).trans hcut
  have hs : 0<s := by
    by_contra! hs
    have hsz : s=0 := by omega
    have hK1 : K=1 := by change (2:ℕ)^s=1; rw [hsz,pow_zero]
    omega
  have hp : 1≤p := Nat.mul_pos hs (by omega)
  have hg : Measurable g := normalizedOriginalGradient_measurable h xstar _
  exact ⟨implementedStep_measurable hp _ _ _ _ hg,bareLeaf_measurable _ _ _ hg⟩

end
end ColdStartV13.VisitDriverMeasurable

#print axioms ColdStartV13.VisitDriverMeasurable.bareLeaf_measurable
#print axioms ColdStartV13.VisitDriverMeasurable.implementedStep_measurable
#print axioms ColdStartV13.VisitDriverMeasurable.scheduled_validity


#assert_standard_axioms ColdStartV13.VisitDriverMeasurable.normalizedOriginalGradient_measurable
#assert_standard_axioms ColdStartV13.VisitDriverMeasurable.scheduled_validity
