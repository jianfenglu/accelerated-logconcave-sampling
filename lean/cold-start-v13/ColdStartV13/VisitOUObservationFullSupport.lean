import ColdStartV13.VisitKernelOUScoreMeasurability
import ColdStartV13.HeatTail
import Mathlib.MeasureTheory.Measure.OpenPos

namespace ColdStartV13.VisitOUObservationFullSupport
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.HeatTail ColdStartV13.HeatEquation ColdStartV13.RelativeDeBruijn
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.VisitKernelOUScoreMeasurability
open private clock_pos from ColdStartV13.OUIntegratedMark
noncomputable section

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Every nonempty open set has positive mass under the exact positive-time
lower Gaussian observation, even for singular high priors. -/
theorem observedPair_isOpenPosMeasure (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0<t) :
    ((p.prod (stdGaussian E)).map (observedPair t)).IsOpenPosMeasure := by
  have hu := clock_pos ht
  have hD := gaussian_density_contDiff_pos p hu
  have hHeat : (heatLaw p (clock t)).IsOpenPosMeasure := by
    rw [heatLaw_eq_densityLaw p hu, densityLaw]
    exact (withDensity_absolutelyContinuous'
      (hD.1.continuous.measurable.ennreal_ofReal.aemeasurable)
      (Eventually.of_forall fun y => (ENNReal.ofReal_pos.mpr (hD.2 y)).ne')).isOpenPosMeasure
  let h := fun x : E => Real.exp (-t) • x
  have hh : Continuous h := continuous_const.smul continuous_id
  have hS : Function.Surjective h := by
    intro y
    refine ⟨Real.exp t • y,?_⟩
    simp only [h,smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]
  have hObs : (p.prod (stdGaussian E)).map (observedPair t) =
      (heatLaw p (clock t)).map h := by
    unfold heatLaw
    rw [Measure.map_map hh.measurable (by fun_prop)]
    rfl
  rw [hObs]
  exact hh.isOpenPosMeasure_map hS

/-- A canonical conditional-mean identity on the exact lower law identifies
the pointwise field and its derivative on that fibre, not just a version. -/
theorem exact_projected_mark_derivative (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0<t) {f g : E → F} (hf : Integrable f p) (hg : Continuous g)
    (hProj : g =ᵐ[(p.prod (stdGaussian E)).map (observedPair t)] ouMark p f t) :
    g = ouMark p f t ∧ fderiv ℝ g = fderiv ℝ (ouMark p f t) := by
  let : ((p.prod (stdGaussian E)).map (observedPair t)).IsOpenPosMeasure :=
    observedPair_isOpenPosMeasure p ht
  have hC : Continuous (ouMark p f t) :=
    continuous_iff_continuousAt.mpr fun x => (ouMark_differentiable_all p hf t x).continuousAt
  have hEq := (Continuous.ae_eq_iff_eq _ hg hC).1 hProj
  exact ⟨hEq,hEq ▸ rfl⟩

open scoped ProbabilityTheory MeasureTheory in
def observedFibreKernel {A : Type*} [MeasurableSpace A]
    (κ : Kernel A E) (t : ℝ) : Kernel A E :=
  (κ.prod (Kernel.const A (stdGaussian E))).map (observedPair t)

theorem observedFibreKernel_apply {A : Type*} [MeasurableSpace A]
    (κ : Kernel A E) [IsMarkovKernel κ] (t : ℝ) (x : A) :
    observedFibreKernel κ t x = ((κ x).prod (stdGaussian E)).map (observedPair t) := by
  have hO : Measurable (observedPair (E:=E) t) := by unfold observedPair; fun_prop
  rw [observedFibreKernel,Kernel.map_apply _ hO,Kernel.prod_apply,Kernel.const_apply]

instance observedFibreKernel_markov {A : Type*} [MeasurableSpace A]
    (κ : Kernel A E) [IsMarkovKernel κ] (t : ℝ) : IsMarkovKernel (observedFibreKernel κ t) :=
  ⟨fun x => by
    rw [observedFibreKernel_apply]
    have hO : Measurable (observedPair (E:=E) t) := by unfold observedPair; fun_prop
    exact (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2 inferInstance⟩


open scoped ProbabilityTheory MeasureTheory in
/-- A joint a.e. score identity at lower precision supplies exact lower
momentum derivatives in almost every retained fibre. -/
theorem actual_projected_fibre_derivative {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    {t : ℝ} (ht : 0<t) {f g : A×E → F}
    (hf : Integrable f (ν ⊗ₘ κ)) (hg : ∀ᵐ x ∂ν, Continuous (fun y => g (x,y)))
    (hProj : g =ᵐ[ν ⊗ₘ observedFibreKernel κ t]
      fun z => ouMark (κ z.1) (fun y => f (z.1,y)) t z.2) :
    ∀ᵐ x ∂ν, (fun y => g (x,y)) = ouMark (κ x) (fun y => f (x,y)) t ∧
      fderiv ℝ (fun y => g (x,y)) = fderiv ℝ (ouMark (κ x) (fun y => f (x,y)) t) := by
  have hI := ((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf).1
  have hP := Measure.ae_ae_of_ae_compProd hProj
  filter_upwards [hI,hg,hP] with x hix hgx hpx
  rw [observedFibreKernel_apply] at hpx
  exact exact_projected_mark_derivative (κ x) ht hix hgx hpx

end
end ColdStartV13.VisitOUObservationFullSupport
