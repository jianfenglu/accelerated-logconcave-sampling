import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The source normalized lower joint Gibbs law from a normalized
position tilt and a genuine conditional Gaussian-relative density.
Position and momentum reference measures can be arbitrary. -/
namespace ColdStartV13.VisitRetainedDensityAlignment
open Real MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def conditionalTiltKernel (γ : Measure Y) [IsProbabilityMeasure γ] (V : X → Y → ℝ) :
    Kernel X Y :=
  (Kernel.const X γ).withDensity (fun x y => ENNReal.ofReal (exp (V x y)))

theorem normalized_conditionalTiltKernel_apply (γ : Measure Y) [IsProbabilityMeasure γ]
    (V : X → Y → ℝ) (hV : Measurable (Function.uncurry V)) (x : X)
    (hMass : (∫ y, exp (V x y) ∂γ) = 1) :
    conditionalTiltKernel γ V x = γ.tilted (V x) := by
  unfold conditionalTiltKernel Measure.tilted
  rw [Kernel.withDensity_apply _ hV.exp.ennreal_ofReal,Kernel.const_apply,hMass]
  simp only [div_one]

set_option maxHeartbeats 170000 in
theorem retained_normalized_tilt_alignment (ν : Measure X) [SFinite ν]
    (γ : Measure Y) [IsProbabilityMeasure γ] (U : X → ℝ) (V : X → Y → ℝ)
    (hU : Measurable U) (hV : Measurable (Function.uncurry V))
    (hIU : Integrable (fun x => exp (U x)) ν)
    (hIV : ∀ x, Integrable (fun y => exp (V x y)) γ)
    (hMass : ∀ x, (∫ y, exp (V x y) ∂γ) = 1) :
    let K := fun z : X×Y => U z.1+V z.1 z.2
    Integrable (fun z => exp (K z)) (ν.prod γ) ∧
      ((ν.tilted U) ⊗ₘ conditionalTiltKernel γ V) = (ν.prod γ).tilted K := by
  let K := fun z : X×Y => U z.1+V z.1 z.2
  let η := conditionalTiltKernel γ V
  have hM : Measurable K := (hU.comp measurable_fst).add hV
  have hJ : Integrable (fun z => exp (K z)) (ν.prod γ) := by
    refine (integrable_prod_iff hM.exp.aestronglyMeasurable).2 ⟨?_,?_⟩
    · exact ae_of_all _ fun x => by
        change Integrable (fun y => exp (U x+V x y)) γ
        simp only [exp_add]
        exact (hIV x).const_mul _
    · have he (x : X) : (∫ y, ‖exp (K (x,y))‖ ∂γ) = exp (U x) := by
        simp_rw [Real.norm_of_nonneg (exp_pos _).le]
        simp only [K,exp_add,integral_const_mul,hMass,mul_one]
      simp_rw [he]
      exact hIU
  have hN (x : X) : IsProbabilityMeasure (η x) := by
    rw [normalized_conditionalTiltKernel_apply γ V hV x (hMass x)]
    exact isProbabilityMeasure_tilted (hIV x)
  let : IsMarkovKernel ((Kernel.const X γ).withDensity (fun x y => ENNReal.ofReal (exp (V x y)))) := ⟨hN⟩
  refine ⟨hJ,?_⟩
  have hZ : (∫ z, exp (K z) ∂ν.prod γ) = ∫ x, exp (U x) ∂ν := by
    rw [integral_prod _ hJ]
    simp only [K,exp_add,integral_const_mul,hMass,mul_one]
  change ((ν.tilted U) ⊗ₘ η) = _
  unfold Measure.tilted
  have hA : Measurable (fun x => ENNReal.ofReal (exp (U x)/(∫ x, exp (U x) ∂ν))) :=
    (hU.exp.div_const _).ennreal_ofReal
  have hB : Measurable (Function.uncurry (fun x y => ENNReal.ofReal (exp (V x y)))) :=
    hV.exp.ennreal_ofReal
  rw [show η = (Kernel.const X γ).withDensity (fun x y => ENNReal.ofReal (exp (V x y))) from rfl,
    Measure.withDensity_compProd_withDensity (κ:=Kernel.const X γ) hA hB,Measure.compProd_const,hZ]
  congr 1
  funext z
  change ENNReal.ofReal (exp (U z.1)/(∫ x, exp (U x) ∂ν)) *
      ENNReal.ofReal (exp (V z.1 z.2)) = ENNReal.ofReal (exp (K z)/(∫ x, exp (U x) ∂ν))
  rw [←ENNReal.ofReal_mul (by positivity)]
  simp only [K,exp_add]
  congr 1
  ring

end
end ColdStartV13.VisitRetainedDensityAlignment
open ColdStartV13.VisitRetainedDensityAlignment
#print axioms retained_normalized_tilt_alignment
