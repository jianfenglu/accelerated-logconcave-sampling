import ColdStartV13.VisitGainTimeUniformLogJets
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Transfer the actual common-ball unit-heat jet budget from the finite
Euclidean cumulant chart to the Hilbert norm of the original physical
joint phase, by an isometry rather than a dimension-dependent norm swap. -/
namespace ColdStartV13.VisitGainTimeHilbertUnitLogJets
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ContDiff
open ColdStartV13.HeatEquation (density normalizer weight prefactor)
open ColdStartV13.HeatTail (ballMass)
open ColdStartV13.GaussianSobolev (V)
noncomputable section
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem ball (e : E≃ₗᵢ[ℝ]F) (μ : Measure E) (R : ℝ) :
    ballMass (μ.map e) R=ballMass μ R := by
  unfold ballMass
  rw [map_measureReal_apply e.continuous.measurable Metric.isClosed_closedBall.measurableSet]
  have h : (e : E→F) ⁻¹' Metric.closedBall 0 R=Metric.closedBall 0 R := by
    ext x
    simp only [mem_preimage,mem_closedBall_zero_iff,e.norm_map]
  rw [h]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem heat (e : E≃ₗᵢ[ℝ]F) (μ : Measure E) (y : E) :
    density (μ.map e) 1 (e y)=density μ 1 y := by
  unfold density
  have h : prefactor F 1=prefactor E 1 := by
    unfold prefactor
    rw [e.toLinearEquiv.finrank_eq]
  rw [h]
  congr 1
  unfold normalizer
  have hw : Continuous (weight 1 (e y)) := by unfold weight; fun_prop
  rw [integral_map e.continuous.measurable.aemeasurable hw.aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [weight,←e.map_sub,e.norm_map]

section Data
omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem actual (n : ℕ) {R m : ℝ} (hR : 0≤R) (hm : 0<m) :
    ∃ C≥1,∀ (μ : Measure E) [IsProbabilityMeasure μ],m≤ballMass μ R→
      ContDiff ℝ ω (fun y=>Real.log (density μ 1 y)) ∧
      ∀ j : ℕ,1≤j→j≤n→∀ y:E,
        ‖iteratedFDeriv ℝ j (fun y=>Real.log (density μ 1 y)) y‖≤C*(1+‖y‖)^(3*n+1) := by
  let ι := Fin (Module.finrank ℝ E)
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e : E≃ₗᵢ[ℝ] V ι := (stdOrthonormalBasis ℝ E).repr
  obtain ⟨C,hC,hC'⟩:=VisitGainTimeUniformLogJets.heat (ι:=ι) n hR hm
  refine ⟨C,hC,?_⟩
  intro μ _ hB
  let M := μ.map e
  let : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).2 inferInstance
  have hM : m≤ballMass M R := by rw [ball e μ R];exact hB
  let F := fun y=>Real.log (density M 1 y)
  have hF : ContDiff ℝ ω F := (hC' M hM).1
  have eq : (fun y=>Real.log (density μ 1 y))=F ∘ e :=
    funext (fun y=>congrArg Real.log (heat e μ y).symm)
  rw [eq]
  refine ⟨hF.comp e.toContinuousLinearEquiv.contDiff,?_⟩
  intro j hj hjn y
  rw [e.norm_iteratedFDeriv_comp_right F y j,←e.norm_map y]
  exact (hC' M hM).2 j hj hjn (e y)

#print axioms ball
#print axioms heat
#print axioms actual
end Data
end
end ColdStartV13.VisitGainTimeHilbertUnitLogJets
