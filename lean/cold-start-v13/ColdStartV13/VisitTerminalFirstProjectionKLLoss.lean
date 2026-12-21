import ColdStartV13.VisitTerminalFirstProjectionFibre
import ColdStartV13.VisitTerminalConditionalKLLoss
import ColdStartV13.VisitComplementDensity

namespace ColdStartV13.VisitTerminalFirstProjectionKLLoss
open Real MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitTerminalConditionalKLLoss
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos stdGaussian_eq_densityLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff
noncomputable section

variable {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Pooled exact loss under the first projection on the native
complement. Supply the actual regular conditional density and the
same discarded covector. No arc-parametric bound or counterfactual
variance enters the sharp half-Fisher coefficient. -/
theorem actual (ν r : Measure A) [IsFiniteMeasure ν] [IsFiniteMeasure r]
    (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E→ℝ) (hf : ∀ a,ContDiff ℝ 1 (fun n=>f (a,n)))
    (hfp : ∀ z,0<f z) (hκ : ∀ a,κ a=densityLaw volume (fun n=>f (a,n)))
    (F : A×E→E→L[ℝ]ℝ) (hM : Measurable F)
    (hF : ∀ a n,F (a,n)=fderiv ℝ (fun m=>log (f (a,m))+(1/2)*‖m‖^2) n) :
    let D := ∫⁻ a,klDiv (κ a) (stdGaussian E) ∂ν
    klDiv (ν ⊗ₘ κ) (r.prod (stdGaussian E))=klDiv ν r+D ∧
      D≤ENNReal.ofReal (1/2)*(∫⁻ z,ENNReal.ofReal (‖F z‖^2) ∂ν ⊗ₘ κ) := by
  intro D
  let η := Kernel.const A (stdGaussian E)
  let : IsMarkovKernel η := inferInstance
  let B := fun z : A×E=>ENNReal.ofReal (‖F z‖^2)
  have hB : Measurable B := (hM.norm.pow_const 2).ennreal_ofReal
  let J := fun a=>∫⁻ n,B (a,n) ∂κ a
  have hJ : Measurable J := hB.lintegral_kernel_prod_right'
  have hAC (a : A) : κ a ≪ η a := by
    rw [hκ a,show η a=stdGaussian E from Kernel.const_apply _ _,stdGaussian_eq_densityLaw]
    exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous'
      stdDensity_contDiff.continuous.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun n=>(ENNReal.ofReal_pos.mpr (stdDensity_pos n)).ne'))
  have hPrice (a : A) : klDiv (κ a) (η a)≤ENNReal.ofReal (1/2)*J a := by
    have h := VisitTerminalFirstProjectionFibre.actual (κ a) (fun n=>f (a,n)) (hf a)
      (fun n=>hfp (a,n)) (hκ a)
    simpa only [η,Kernel.const_apply,J,B,hF] using h
  obtain ⟨hK,hL⟩ := priced_projection ν r κ η (ae_of_all _ hAC) J (ae_of_all _ hPrice) hJ
  refine ⟨by simpa only [η,Kernel.const_apply,Measure.compProd_const] using hK,?_⟩
  rw [Measure.lintegral_compProd hB]
  exact hL

end
end ColdStartV13.VisitTerminalFirstProjectionKLLoss
#print axioms ColdStartV13.VisitTerminalFirstProjectionKLLoss.actual
