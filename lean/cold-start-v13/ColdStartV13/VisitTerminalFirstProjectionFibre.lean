import ColdStartV13.VisitTerminalProjectionFibreTilt
import ColdStartV13.ExactLMCMixing

namespace ColdStartV13.VisitTerminalFirstProjectionFibre
open Set Real MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GibbsCurvature ColdStartV13.ExactLMCMixing
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitTerminalShearReferenceLaw
open scoped ENNReal ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- First projection: on the actual discarded orthogonal complement,
the reference is its standard Gaussian. This is the same exact
normalized-fibre tilt proof with no position shear, and hence gives
the original factor one half with no artificial ambient dimension
cost. -/
theorem nontrivial_fibre [Nontrivial E] (P : Measure E) [IsProbabilityMeasure P] (f : E→ℝ)
    (hf : ContDiff ℝ 1 f) (hfp : ∀ z,0<f z) (hP : P=densityLaw volume f) :
    klDiv P (stdGaussian E) ≤ ENNReal.ofReal (1/2)*
      ∫⁻ n,ENNReal.ofReal (‖fderiv ℝ (fun y=>log (f y)+(1/2)*‖y‖^2) n‖^2) ∂P := by
  let V := fun _ : E=>(0:ℝ)
  have hV : ContDiff ℝ 1 V := contDiff_const
  have hVC : ConvexOn ℝ univ V := convexOn_const _ convex_univ
  have hPot : potential V 0 (0:E)=quadratic (E:=E) 1 := by
    funext n
    simp only [potential,V,quadratic,zero_add]
  have hI : Integrable (fun n=>exp (-potential V 0 (0:E) n)) volume := by
    rw [hPot]
    exact quadratic_integrable one_pos
  have h := VisitTerminalProjectionFibreTilt.shear P f V hf hfp hP hV hVC 0 0 hI
  dsimp only at h
  rw [hPot] at h
  simpa only [gaussian_eq_gibbs_quadratic,quadratic] using h


/-- First projection: on the actual discarded orthogonal complement,
the reference is its standard Gaussian. This is the same exact
normalized-fibre tilt proof with no position shear, and hence gives
the original factor one half with no artificial ambient dimension
cost. -/
theorem actual (P : Measure E) [IsProbabilityMeasure P] (f : E→ℝ)
    (hf : ContDiff ℝ 1 f) (hfp : ∀ z,0<f z) (hP : P=densityLaw volume f) :
    klDiv P (stdGaussian E) ≤ ENNReal.ofReal (1/2)*
      ∫⁻ n,ENNReal.ofReal (‖fderiv ℝ (fun y=>log (f y)+(1/2)*‖y‖^2) n‖^2) ∂P := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    let : Subsingleton E := h
    have heq : P=stdGaussian E := by
      ext A hA
      by_cases h₀ : (0:E)∈A
      · have hU : A=univ := by
          ext z
          rw [Subsingleton.elim z (0:E)]
          simp only [h₀,mem_univ]
        rw [hU,measure_univ,measure_univ]
      · have hU : A=∅ := by
          ext z
          rw [Subsingleton.elim z (0:E)]
          simp only [h₀,notMem_empty]
        rw [hU,measure_empty,measure_empty]
    rw [heq,klDiv_self]
    exact bot_le
  | inr h =>
    let : Nontrivial E := h
    exact nontrivial_fibre P f hf hfp hP

end
end ColdStartV13.VisitTerminalFirstProjectionFibre
#print axioms ColdStartV13.VisitTerminalFirstProjectionFibre.actual
