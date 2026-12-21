import ColdStartV13.OUGradientBudget
/-! The actual OU conditional mean and its Hilbert–Schmidt time budget. -/
namespace ColdStartV13.OURetainedMark
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.OUJointMark ColdStartV13.HeatMarkCoupling ColdStartV13.OUIntegratedMark
open ColdStartV13.GaussianHilbertSchmidt
open scoped ENNReal Topology MeasureTheory ProbabilityTheory
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable [FiniteDimensional ℝ F]
open ColdStartV13.OUGradientBudget

/-- Retained data may have an arbitrary distribution. The prior and mark
are taken in each genuine conditional-law fibre, and the resulting
time-integrated budgets are averaged with respect to the data law. -/
theorem ou_gradient_budget_retained {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    {f : A×E → F} (hfM : StronglyMeasurable f) (hf : MemLp f 2 (ν ⊗ₘ κ)) :
    (∫⁻ a, (∫⁻ t in Ioi (0:ℝ), (∫⁻ z : E×E,
      ENNReal.ofReal (2*hsSq (fderiv ℝ (ouMark (κ a) (fun x => f (a,x)) t)
        (observedPair t z))) ∂((κ a).prod (stdGaussian E)) ) ∂volume) ∂ν)
      ≤ ENNReal.ofReal (∫ z, ‖f z‖^2 ∂(ν ⊗ₘ κ)) := by
  have hI : Integrable (fun z => ‖f z‖^2) (ν ⊗ₘ κ) :=
    hf.integrable_norm_pow (p:=2) (by norm_num)
  have hF := (Measure.integrable_compProd_iff hI.aestronglyMeasurable).1 hI
  have hBound (a : A) (ha : Integrable (fun x => ‖f (a,x)‖^2) (κ a)) :
      (∫⁻ t in Ioi (0:ℝ), ∫⁻ z : E×E,
        ENNReal.ofReal (2*hsSq (fderiv ℝ (ouMark (κ a) (fun x => f (a,x)) t)
          (observedPair t z))) ∂((κ a).prod (stdGaussian E))) ≤
        ∫⁻ x, ENNReal.ofReal (‖f (a,x)‖^2) ∂(κ a) := by
    have hm := hfM.comp_measurable (show Measurable (fun x : E => (a,x)) from
      measurable_const.prodMk measurable_id)
    have hLp : MemLp (fun x => f (a,x)) 2 (κ a) :=
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ha
    rw [← ofReal_integral_eq_lintegral_ofReal ha (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ou_gradient_budget hm hLp
  calc
    _ ≤ ∫⁻ a, ∫⁻ x, ENNReal.ofReal (‖f (a,x)‖^2) ∂(κ a) ∂ν :=
      lintegral_mono_ae (hF.1.mono hBound)
    _ = _ := by
      have hM : Measurable (fun z : A×E => ENNReal.ofReal (‖f z‖^2)) :=
        (hfM.norm.pow 2).measurable.ennreal_ofReal
      rw [← Measure.lintegral_compProd hM,
        ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _)]


end
end ColdStartV13.OURetainedMark
