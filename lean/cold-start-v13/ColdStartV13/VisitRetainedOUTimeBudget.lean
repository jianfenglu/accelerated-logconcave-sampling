import ColdStartV13.OURetainedMark
import ColdStartV13.VisitMomentumClock
import ColdStartV13.VisitBorelDerivativeEnergy

/-! Exact derivative-time budget of the genuinely projected mark,
with arbitrary retained data and the source precision clock. -/
namespace ColdStartV13.VisitRetainedOUTimeBudget
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.OURetainedMark ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.GaussianHilbertSchmidt ColdStartV13.VisitMomentumClock
open scoped ENNReal
noncomputable section
variable {A E F : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]

def fibreEnergy (κ : Kernel A E) (f : A×E → F) (t : ℝ) (x : A) : ℝ≥0∞ :=
  ∫⁻ z : E×E, ENNReal.ofReal
     (2*hsSq (fderiv ℝ (ouMark (κ x) (fun y => f (x,y)) t) (observedPair t z)))
       ∂((κ x).prod (stdGaussian E))

omit [BorelSpace E] [CompleteSpace F] [FiniteDimensional ℝ F] in
theorem fibreEnergy_measurable_of_observed (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → F)
    (hM : Measurable (fun q : (ℝ×A)×(E×E) =>
      ENNReal.ofReal (2*hsSq (fderiv ℝ (ouMark (κ q.1.2) (fun y => f (q.1.2,y)) q.1.1)
        (observedPair q.1.1 q.2))))) :
    Measurable (Function.uncurry (fibreEnergy κ f)) := by
  let Λ : Kernel (ℝ×A) (E×E) := (κ.prod (Kernel.const A (stdGaussian E))).comap Prod.snd measurable_snd
  have h := hM.lintegral_kernel_prod_right' (κ:=Λ)
  change Measurable (fun q : ℝ×A => fibreEnergy κ f q.1 q.2)
  simpa only [Λ,Kernel.comap_apply,Kernel.prod_apply,Kernel.const_apply,fibreEnergy] using h

set_option maxHeartbeats 180000 in
theorem retained_source_precision_time_budget
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    {f : A×E → F} (hfM : StronglyMeasurable f) (hf : MemLp f 2 (ν ⊗ₘ κ))
    (hMeas : Measurable (Function.uncurry (fibreEnergy κ f)))
    {c a b v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (ha : 10 ≤ a) (hb : a ≤ b) (hbv : b < v) :
    (∫⁻ p in Icc a b, ∫⁻ x, fibreEnergy κ f (ouPrecisionClock c v p) x ∂ν) ≤
      ENNReal.ofReal (8*v^2) * ENNReal.ofReal (∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
  let G := fun (p : ℝ) (x : A) => fibreEnergy κ f (ouPrecisionClock c v p) x
  have ht : Measurable (ouPrecisionClock c v) := by
    unfold ouPrecisionClock ColdStartV13.VisitSparePrecisionSpeed.spareLogGain
    unfold ColdStartV13.VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have hG : Measurable (Function.uncurry G) :=
    hMeas.comp ((ht.comp measurable_fst).prodMk measurable_snd)
  have hT : Measurable (fun x => ∫⁻ t in Ioi (0:ℝ), fibreEnergy κ f t x) :=
    hMeas.lintegral_prod_left'
  have hE := ou_gradient_budget_retained ν κ hfM hf
  rw [show (∫⁻ p in Icc a b, ∫⁻ x, fibreEnergy κ f (ouPrecisionClock c v p) x ∂ν) =
      (∫⁻ x, (∫⁻ p in Icc a b, G p x) ∂ν) from lintegral_lintegral_swap hG.aemeasurable]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (8*v^2) *
        (∫⁻ t in Ioi (0:ℝ), fibreEnergy κ f t x) ∂ν :=
      lintegral_mono fun x => clock_lintegral_transfer hc₀ hc₁ ha hb hbv (fun t => fibreEnergy κ f t x)
    _ = ENNReal.ofReal (8*v^2) *
        (∫⁻ x, (∫⁻ t in Ioi (0:ℝ), fibreEnergy κ f t x) ∂ν) := lintegral_const_mul _ hT
    _ ≤ _ := mul_le_mul_right (by exact hE) _

end
end ColdStartV13.VisitRetainedOUTimeBudget

open ColdStartV13.VisitRetainedOUTimeBudget
#print axioms fibreEnergy_measurable_of_observed
#print axioms retained_source_precision_time_budget
