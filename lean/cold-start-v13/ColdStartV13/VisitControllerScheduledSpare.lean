import ColdStartV13.VisitControllerObservationLaw
import ColdStartV13.VisitShiftedPrecisionSchedule

/-! Direct consumer of the actual controller spare source at the
manuscript's integer precision schedule. The only remaining analytic
input is the global score moment (and score measurability), on the
actual upper observation measure. -/
namespace ColdStartV13.VisitControllerScheduledSpare
open MeasureTheory ProbabilityTheory Real Set WithLp
open ColdStartV13.VisitControllerObservationLaw ColdStartV13.VisitControllerSpareDictionary
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitSourceConditionalScore
open ColdStartV13.VisitPhysicalMomentumLower ColdStartV13.VisitSpectralTailDecay
open ColdStartV13.VisitMatrixEntropyEndpoints ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitController
open ColdStartV13.VisitShiftedPrecisionSchedule
noncomputable section
set_option maxHeartbeats 400000
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

theorem actual_spare_scheduled_score {p d A₀ K s j : ℕ}
    (hp : 1 ≤ p) (hA : 1 ≤ A₀) (hK : 16 ≤ K) (hKs : K=2^s)
    (hj : j<100*Precision.bits A₀ K s) (hd : 0 < d) (hdU : (d:ℝ) ≤ Precision.W K)
    (H t : ℕ) (g₁ g₂ : ℝ) {v C : ℝ} (hC : 0 ≤ C)
    (hv : v ∈ Icc (lowerLeft j+2) (lowerLeft j+3))
    (η : Measure Ω) [IsProbabilityMeasure η]
    {side : Ω → A} (hside : Measurable side) {P : Ω → Vec d} (hP : Measurable P)
    {ω : Ω → Realization d} (hω : Measurable ω)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχB : ∀ p', 0 ≤ χ p' ∧ χ p' ≤ 1)
    (u : (A×ArraySpace (actualCount p H) d)×Space d → Space d)
    (J : A×ArraySpace (actualCount p H) d → Space d)
    (hu : MemLp u 4 ((η.prod (stdGaussian (Space d))).map (controllerSpareObserved p H t g₁ g₂ v side P ω)))
    (hw : MemLp (fun q => u q-J q.1) 4
      ((η.prod (stdGaussian (Space d))).map (controllerSpareObserved p H t g₁ g₂ v side P ω)))
    (hMoment : (∫ q, ‖u q-J q.1‖^4 ∂
      ((η.prod (stdGaussian (Space d))).map (controllerSpareObserved p H t g₁ g₂ v side P ω)))
        ≤ (Precision.ε₀ A₀ K)^(-C)) :
    let c := fun _ : A×ArraySpace (actualCount p H) d => spareCurvature p H g₁ g₂
    let m := keptSpareContraction (p:=p) (H:=H) (d:=d) (A:=A) g₁ g₂
    let S := η.map (controllerSpareSeed p H t g₁ g₂ side P ω)
    let U := (η.prod (stdGaussian (Space d))).map (controllerSpareObserved p H t g₁ g₂ v side P ω)
    let L : ℝ := Precision.bits A₀ K s
    let b := threshold (C+8) L v
    let T := fun q : (A×ArraySpace (actualCount p H) d)×Space d =>
      physicalClockOperator (sourceSparePrior S.condKernel c m q.1) χ (c q.1)
        (lowerLeft j) (lowerLeft j+1) v q.2
    (∫ q, ‖T q‖^2*‖u q‖^2 ∂U) ≤ (b^2+2)*(∫ q, ‖u q‖^2 ∂U)+8*(2:ℝ)^(-4*L) := by
  dsimp only
  let c := fun _ : A×ArraySpace (actualCount p H) d => spareCurvature p H g₁ g₂
  let m := keptSpareContraction (p:=p) (H:=H) (d:=d) (A:=A) g₁ g₂
  let S := η.map (controllerSpareSeed p H t g₁ g₂ side P ω)
  have hSM := controllerSpareSeed_measurable p H t g₁ g₂ hside hP hω
  have : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff hSM.aemeasurable).2 inferInstance
  have hpv : 10 ≤ v := by unfold lowerLeft at hv; linarith [hv.1,show 0 ≤ (j:ℝ) by positivity]
  have hLaw' := controller_spare_observed_law hp H t g₁ g₂ hpv η hside hP hω
  rw [hLaw'] at hu hw hMoment ⊢
  rw [ε₀_spectral_target hK hKs] at hMoment
  have hcB : ∀ᵐ y ∂S.fst, 0 ≤ c y ∧ c y ≤ 1/128 := ae_of_all _ (fun _ =>
    ⟨(spareCurvature_budget hp H g₁ g₂).1,(spareCurvature_budget hp H g₁ g₂).2.1⟩)
  have hm : Measurable m := (lift (actualDirection p H g₁ g₂)).adjoint.continuous.measurable.comp measurable_snd
  have hD₀ : 0 < dimension (Fin d) := by
    simp only [dimension,Fintype.card_fin,Nat.cast_pos]
    exact hd
  have hDU : dimension (Fin d) ≤ Precision.W K := by simpa only [dimension,Fintype.card_fin] using hdU
  obtain ⟨hL,ha,hal,hlv,hlen,hvl⟩ := shift_schedule_bounds hA hK hKs hj
    (show lowerLeft j+1 ∈ Icc (lowerLeft j) (lowerLeft j+1) from ⟨by linarith,le_rfl⟩) hv
  exact source_spare_global_adjoint (I:=Fin d) S hχ hχB measurable_const hcB hm
    ha hal hlv hlen hD₀ hL hC (log_actual_dimension_le hA hKs hD₀ hDU) hvl
    u J hu hw hMoment

end
end ColdStartV13.VisitControllerScheduledSpare
open ColdStartV13.VisitControllerScheduledSpare
#print axioms actual_spare_scheduled_score
