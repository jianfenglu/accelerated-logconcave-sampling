import ColdStartV13.VisitGaussianV0704Step81GaussianTestAverage
import ColdStartV13.VisitGaussianV0704Step80TransportTest
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

open private ColdStartV13.VisitGaussianV0704Step80TransportTest.integrable_bounded
  from ColdStartV13.VisitGaussianV0704Step80TransportTest
namespace ColdStartV13.VisitGaussianV0704Step92DecoderTestTelescope
open MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction NNReal ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

def TestClose (p q : Measure E) (e : ℝ) : Prop :=
  ∀ (f : E→ᵇℝ) {L : ℝ≥0},0<L→LipschitzWith L f→
    |(∫ x,f x ∂p)-(∫ x,f x ∂q)|≤(L:ℝ)*e

/-- A true same-tape L² coupling controls every bounded Lipschitz
test uniformly. Using tests avoids any multistage measurability
assumption on choices of conditional optimal transport. -/
theorem of_tape {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p q : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (A B : Ω→E) (hA : HasLaw A p μ) (hB : HasLaw B q μ) {e : ℝ}
    (hf : MemLp (fun w=>A w-B w) 2 μ)
    (h : lpNorm (fun w=>A w-B w) 2 μ≤e) :
    TestClose p q e := by
  intro f L _ hLip
  have hAi : Integrable (fun w=>f (A w)) μ :=
    hA.integrable_comp (ColdStartV13.VisitGaussianV0704Step80TransportTest.integrable_bounded p f)
  have hBi : Integrable (fun w=>f (B w)) μ :=
    hB.integrable_comp (ColdStartV13.VisitGaussianV0704Step80TransportTest.integrable_bounded q f)
  have hAi' : (∫ w,f (A w) ∂μ)=(∫ x,f x ∂p) :=
    hA.integral_comp (f:=fun u=>f u) f.continuous.aestronglyMeasurable
  have hBi' : (∫ w,f (B w) ∂μ)=(∫ x,f x ∂q) :=
    hB.integral_comp (f:=fun u=>f u) f.continuous.aestronglyMeasurable
  rw [←hAi',←hBi',←integral_sub hAi hBi,←Real.norm_eq_abs]
  have H (w : Ω) : ‖f (A w)-f (B w)‖≤(L:ℝ)*‖A w-B w‖ := hLip.norm_sub_le _ _
  have hd : Integrable (fun w=>‖A w-B w‖) μ := (hf.integrable (by norm_num)).norm
  have hN : Integrable (fun w=>‖f (A w)-f (B w)‖) μ := (hAi.sub hBi).norm
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hN
    (hd.const_mul _) H).trans ?_)
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  rw [←lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞)≤2))).trans h

private theorem integral_push (p : Measure E) [IsProbabilityMeasure p]
    (K : Kernel E E) [IsMarkovKernel K] (f : E→ᵇℝ) :
    (∫ y,f y ∂(K ∘ₘ p))=∫ x,(∫ y,f y ∂K x) ∂p := by
  rw [←Measure.snd_compProd,Measure.snd,integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
  exact Measure.integral_compProd (Integrable.of_bound
    (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun z=>f.norm_coe_le_norm z.2))

private theorem eval_bound (K : Kernel E E) [IsMarkovKernel K] (f : E→ᵇℝ) (x : E) :
    ‖∫ y,f y ∂K x‖≤‖f‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (ColdStartV13.VisitGaussianV0704Step80TransportTest.integrable_bounded (K x) f).norm
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono hi (integrable_const ‖f‖) (fun y=>f.norm_coe_le_norm y)

private theorem eval_integrable (p : Measure E) [IsProbabilityMeasure p]
    (K : Kernel E E) [IsMarkovKernel K] (f : E→ᵇℝ) :
    Integrable (fun x=>∫ y,f y ∂K x) p :=
  Integrable.of_bound f.continuous.stronglyMeasurable.integral_kernel.aestronglyMeasurable
    ‖f‖ (Filter.Eventually.of_forall (eval_bound K f))

/-- Replace one true root/local fitted transition by its exact one
after all previous choices. The exact transition is nonexpansive
on the final class of tests, so at most the two prior RMS budgets
are added, not multiplied by depth-dependent constants. -/
theorem advance (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (A K : Kernel E E) [IsMarkovKernel A] [IsMarkovKernel K] {e δ : ℝ}
    (h : TestClose p q e) (localError : ∀ x,TestClose (A x) (K x) δ)
    (contract : ∀ (f : E→ᵇℝ) {L : ℝ≥0},0<L→LipschitzWith L f→
      LipschitzWith L (fun x=>∫ y,f y ∂K x)) :
    TestClose (A ∘ₘ p) (K ∘ₘ q) (e+δ) := by
  intro f L hL hf
  let a := fun x=>∫ y,f y ∂A x
  let k := fun x=>∫ y,f y ∂K x
  let k' : E→ᵇℝ:=BoundedContinuousFunction.ofNormedAddCommGroup k (contract f hL hf).continuous
    ‖f‖ (eval_bound K f)
  have h₁ : |(∫ x,a x ∂p)-(∫ x,k x ∂p)|≤(L:ℝ)*δ := by
    rw [←integral_sub (eval_integrable p A f) (eval_integrable p K f),←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi : Integrable (fun x=>‖a x-k x‖) p :=
      ((eval_integrable p A f).sub (eval_integrable p K f)).norm
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hi (integrable_const ((L:ℝ)*δ))
        (fun x=>show ‖a x-k x‖≤_ from (Real.norm_eq_abs _).trans_le (localError x f hL hf))
  have h₂ : |(∫ x,k x ∂p)-(∫x,k x ∂q)|≤(L:ℝ)*e :=
    h k' hL (contract f hL hf)
  rw [integral_push p A f,integral_push q K f]
  exact (abs_sub_le _ (∫x,k x ∂p) _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end
end ColdStartV13.VisitGaussianV0704Step92DecoderTestTelescope
#print axioms ColdStartV13.VisitGaussianV0704Step92DecoderTestTelescope.of_tape
#print axioms ColdStartV13.VisitGaussianV0704Step92DecoderTestTelescope.advance
