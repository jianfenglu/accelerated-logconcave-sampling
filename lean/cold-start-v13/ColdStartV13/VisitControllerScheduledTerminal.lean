import ColdStartV13.VisitControllerObservationLaw
import ColdStartV13.VisitShiftedPrecisionSchedule

/-! Direct terminal comparison consumer at the clipped lower and
unclipped shifted upper precision windows of the manuscript. -/
namespace ColdStartV13.VisitControllerScheduledTerminal
open MeasureTheory ProbabilityTheory Real Set WithLp
open ColdStartV13.VisitControllerObservationLaw ColdStartV13.VisitControllerTerminalAxes
open ColdStartV13.VisitTerminalInterpolationGeometry
open ColdStartV13.VisitSourceConditionalScore ColdStartV13.VisitInterpolatedMomentumLower
open ColdStartV13.VisitSpectralTailDecay ColdStartV13.VisitMatrixEntropyEndpoints
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply ColdStartV13.VisitController
open ColdStartV13.VisitShiftedPrecisionSchedule
noncomputable section
set_option maxHeartbeats 370000
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

theorem actual_terminal_scheduled_score {p d A₀ K s j : ℕ}
    (hp : 1 ≤ p) (hA : 1 ≤ A₀) (hK : 16 ≤ K) (hKs : K=2^s)
    (hj : j<100*Precision.bits A₀ K s) (hd : 0 < d) (hdU : (d:ℝ) ≤ Precision.W K)
    (H t : ℕ) (g₁ g₂ : ℝ) {h v C : ℝ} (hC : 0 ≤ C)
    (hv : v ∈ Icc (lowerLeft j+2) (lowerLeft j+3))
    (hh : 0 < h) (hh₁ : h ≤ 1/10) (hne : lowerLeft j ≤ h⁻¹)
    (η : Measure Ω) [IsProbabilityMeasure η]
    {Y : Ω → A} (hY : Measurable Y) {B : Ω → ArraySpace (actualCount p H) d} (hB : Measurable B)
    {ω : Ω → Realization d} (hω : Measurable ω)
    {sel : ℝ → ℝ} (hsel : Measurable sel) (hselB : ∀ p', 0 ≤ sel p' ∧ sel p' ≤ 1)
    (u : (A×Space d)×Space d → Space d) (J : A×Space d → Space d)
    (hu : MemLp u 4 ((η.prod (stdGaussian (Space d))).map (controllerTerminalObserved hp H t g₁ g₂ h v Y B ω)))
    (hw : MemLp (fun q => u q-J q.1) 4
      ((η.prod (stdGaussian (Space d))).map (controllerTerminalObserved hp H t g₁ g₂ h v Y B ω)))
    (hMoment : (∫ q, ‖u q-J q.1‖^4 ∂
      ((η.prod (stdGaussian (Space d))).map (controllerTerminalObserved hp H t g₁ g₂ h v Y B ω)))
        ≤ (Precision.ε₀ A₀ K)^(-C)) :
    let k := chi (actualTerminalGeometry hp H g₁ g₂)
    let S := η.map (controllerTerminalSeed hp H t g₁ g₂ h Y B ω)
    let U := (η.prod (stdGaussian (Space d))).map (controllerTerminalObserved hp H t g₁ g₂ h v Y B ω)
    let L : ℝ := Precision.bits A₀ K s
    let b := threshold (C+8) L v
    let T := fun q : (A×Space d)×Space d =>
      interpolatedClockOperator (S.condKernel q.1) sel k h (lowerLeft j) (clippedRight j h) v q.2
    (∫ q, ‖T q‖^2*‖u q‖^2 ∂U) ≤ (b^2+2)*(∫ q, ‖u q‖^2 ∂U)+8*(2:ℝ)^(-4*L) := by
  dsimp only
  let k := chi (actualTerminalGeometry hp H g₁ g₂)
  let S := η.map (controllerTerminalSeed hp H t g₁ g₂ h Y B ω)
  have hSM := controllerTerminalSeed_measurable hp H t g₁ g₂ h hY hB hω
  have : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff hSM.aemeasurable).2 inferInstance
  rw [controller_terminal_observed_law hp H t g₁ g₂ h v η hY hB hω] at hu hw hMoment ⊢
  rw [ε₀_spectral_target hK hKs] at hMoment
  obtain ⟨hℓ,_,hhwin⟩ := clipped_upper_window hh hh₁ hne hv
  obtain ⟨hL,ha,hal,hlv,hlen,hvl⟩ := shift_schedule_bounds hA hK hKs hj hℓ hv
  have hkB : ∀ᵐ _ ∂S.fst, 0 ≤ k ∧ k ≤ 128/127 := ae_of_all _ (fun _ =>
    (chi_eq_and_bounds (actualTerminalGeometry hp H g₁ g₂)).2)
  have hhB : ∀ᵐ _ ∂S.fst, 0 ≤ h ∧ h ≤ 1/10 ∧ h*(v+2) ≤ 3/2 := ae_of_all _ fun _ =>
    ⟨hh.le,hh₁,hhwin⟩
  have hD₀ : 0 < dimension (Fin d) := by simpa only [dimension,Fintype.card_fin,Nat.cast_pos] using hd
  have hDU : dimension (Fin d) ≤ Precision.W K := by simpa only [dimension,Fintype.card_fin] using hdU
  exact source_interpolated_global_adjoint (I:=Fin d) S hsel hselB measurable_const measurable_const hkB hhB
    ha hal hlv hlen hD₀ hL hC (log_actual_dimension_le hA hKs hD₀ hDU) hvl u J hu hw hMoment

end
end ColdStartV13.VisitControllerScheduledTerminal
open ColdStartV13.VisitControllerScheduledTerminal
#print axioms actual_terminal_scheduled_score
