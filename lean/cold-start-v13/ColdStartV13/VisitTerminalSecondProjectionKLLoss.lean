import ColdStartV13.VisitTerminalProjectionFibreTilt
import ColdStartV13.VisitTerminalConditionalKLLoss

namespace ColdStartV13.VisitTerminalSecondProjectionKLLoss
open Set Real MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GibbsCurvature ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitTerminalShearReferenceLaw ColdStartV13.VisitTerminalConditionalKLLoss
open scoped ENNReal ContDiff
noncomputable section

variable {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace O]

/-- Pool the actual second-projection entropy loss on the retained
(x,O₀) law. Both starting kernels are the actual physical regular
conditional laws: the original normalized fibre supplied by the
native Haar density, and the genuine discarded shear-Gibbs reference.
The test is precisely the derivative of their joint relative log on
the discarded direction (thus accepts the exact u_N-c u₀ renderer). -/
theorem actual (ν r : Measure (E×O)) [IsFiniteMeasure ν] [IsFiniteMeasure r]
    (κ η : Kernel (E×O) E) [IsMarkovKernel κ] [IsMarkovKernel η]
    (V : E→ℝ) (hV : ContDiff ℝ 1 V) (hVC : ConvexOn ℝ univ V)
    (c : ℝ)
    (hi : ∀ x,Integrable (fun n=>exp (-potential V c x n)) volume)
    (hη : ∀ z, η z=gibbs (potential V c z.1))
    (f : (E×O)×E→ℝ) (hf : ∀ z,ContDiff ℝ 1 (fun n=>f (z,n)))
    (hfP : ∀ z,0<f z)
    (hκ : ∀ z,κ z=densityLaw volume (fun n=>f (z,n)))
    (F : ((E×O)×E)→E→L[ℝ]ℝ) (mF : Measurable F)
    (hF : ∀ z n,F (z,n)=fderiv ℝ (fun w=>log (f (z,w))+potential V c z.1 w) n) :
    let D := ∫⁻ z, klDiv (κ z) (η z) ∂ν
    klDiv (ν ⊗ₘ κ) (r ⊗ₘ η) = klDiv ν r+D ∧
    D≤ENNReal.ofReal (1/2)*(∫⁻ y,ENNReal.ofReal (‖F y‖^2) ∂ν ⊗ₘ κ) := by
  intro D
  let B := fun z : (E×O)×E=>ENNReal.ofReal (‖F z‖^2)
  have hB : Measurable B := (mF.norm.pow_const 2).ennreal_ofReal
  let J := fun z : E×O=>∫⁻ n,B (z,n) ∂κ z
  have hJ : Measurable J := hB.lintegral_kernel_prod_right'
  have hPrice (z : E×O) : klDiv (κ z) (η z)≤ENNReal.ofReal (1/2)*J z := by
    rw [hη]
    have h := VisitTerminalProjectionFibreTilt.shear (κ z) (fun n=>f (z,n)) V
      (hf z) (fun n=>hfP (z,n)) (hκ z) hV hVC c z.1 (hi z.1)
    simpa only [J,B,hF] using h
  have hAc (z : E×O) : κ z ≪ η z := by
    rw [hκ,hη]
    let W := potential V c z.1
    have hW : Continuous W := by
      unfold W potential
      fun_prop
    have hP : 0<partition W := partition_pos hW (hi z.1)
    let g := fun n=>exp (-W n)/partition W
    have hgm : Measurable (fun n=>ENNReal.ofReal (g n)) :=
      (hW.neg.measurable.exp.div_const _).ennreal_ofReal
    have hg0 : ∀ᵐ n : E ∂(volume : Measure E), ENNReal.ofReal (g n)≠0 :=
      ae_of_all _ fun n=>(ENNReal.ofReal_pos.mpr (div_pos (exp_pos _) hP)).ne'
    change volume.withDensity (fun n=>ENNReal.ofReal (f (z,n))) ≪
      volume.withDensity (fun n=>ENNReal.ofReal (g n))
    exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous' hgm.aemeasurable hg0)
  obtain ⟨hEq,hI⟩ := priced_projection ν r κ η (ae_of_all _ hAc) J (ae_of_all _ hPrice) hJ
  refine ⟨hEq,?_⟩
  rw [Measure.lintegral_compProd hB]
  exact hI

end
end ColdStartV13.VisitTerminalSecondProjectionKLLoss
#print axioms ColdStartV13.VisitTerminalSecondProjectionKLLoss.actual
