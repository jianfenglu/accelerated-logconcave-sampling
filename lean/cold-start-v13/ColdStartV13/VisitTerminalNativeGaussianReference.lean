import ColdStartV13.VisitTerminalShearReferenceObserved
import ColdStartV13.VisitComplementDensity
import ColdStartV13.ModerateComparisonMoment

namespace ColdStartV13.VisitTerminalNativeGaussianReference
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.GibbsCurvature
open ColdStartV13.VisitTerminalShearReferenceLaw
open ColdStartV13.VisitComplementDensity (stdDensity stdGaussian_eq_densityLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff
noncomputable section

variable {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace O]

theorem shear_integrable (V : E→ℝ) (hV : ContDiff ℝ 1 V) (hVC : ConvexOn ℝ univ V)
    (c : ℝ) (x : E) :
    Integrable (fun n=>exp (-potential V c x n)) volume := by
  have hW : ContDiff ℝ 1 (potential V c x) := by
    unfold potential
    exact (hV.comp (contDiff_const.sub (contDiff_id.const_smul _))).add
      (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hC := VisitTerminalTwoProjectionGeometry.discarded_reference_curvature hVC c x
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨m,hm⟩ := ColdStartV13.ModerateComparisonMoment.exists_strongConvex_mode
    (hW.differentiable (by norm_num)) zero_lt_one hC
  exact gibbs_integrable_of_mode zero_lt_one hC hW.continuous m hm

/-- The literal old reference for (Y,N,O₀) is Gibbs(V) times the
two independent standard Gaussian factors; its image under y→y+cN
has the exact discarded strong-Gibbs regular conditional reference. -/
theorem actual (V : E→ℝ) (hV : ContDiff ℝ 1 V) (hVC : ConvexOn ℝ univ V)
    (hI : Integrable (fun y=>exp (-V y)) volume) (c : ℝ)
    (γ : Measure O) [IsProbabilityMeasure γ] :
    let r := ((gibbs V).prod (stdGaussian E)).map (shear c)
    ∃ η : Kernel (E×O) E, IsMarkovKernel η ∧
      (∀ z, η z=gibbs (potential V c z.1)) ∧
      ((r.prod γ).map VisitTerminalShearReferenceObserved.read)=(r.fst.prod γ) ⊗ₘ η := by
  intro r
  let K₁ := (partition V)⁻¹
  let K₂ := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
  have hK₁ : 0≤K₁ := inv_nonneg.mpr (partition_pos hV.continuous hI).le
  have hK₂ : 0≤K₂ := by dsimp [K₂]; positivity
  have hP : gibbs V=(volume : Measure E).withDensity (fun y=>ENNReal.ofReal (K₁*exp (-V y))) := by
    unfold gibbs Measure.tilted
    congr 1
    funext y
    unfold K₁ partition
    rw [div_eq_mul_inv,mul_comm]
  have hG : stdGaussian E=(volume : Measure E).withDensity (fun n=>ENNReal.ofReal (K₂*exp (-(1/2)*‖n‖^2))) := by
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    congr 1
    funext n
    unfold stdDensity K₂
    congr 2
    ring
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hI
  let : IsProbabilityMeasure r :=
    (Measure.isProbabilityMeasure_map_iff (shear c).measurable.aemeasurable).2 inferInstance
  have hR : r=((volume : Measure E).prod volume).withDensity
      (fun z=>ENNReal.ofReal ((K₁*K₂)*exp (-potential V c z.1 z.2))) := by
    dsimp only [r]
    rw [hP,hG]
    exact shear_density V hV.continuous c hK₁
  exact VisitTerminalShearReferenceObserved.actual V hV.continuous c (K₁*K₂)
    (mul_nonneg hK₁ hK₂) (shear_integrable V hV hVC c) γ r hR

end
end ColdStartV13.VisitTerminalNativeGaussianReference
#print axioms ColdStartV13.VisitTerminalNativeGaussianReference.actual
