import ColdStartV13.VisitGeneralRawDerivativeEnergy
import ColdStartV13.VisitLiteralShiftedEasyTerm
import ColdStartV13.VisitMixedOperatorCoordinates
import ColdStartV13.VisitGramGeometry

namespace ColdStartV13.VisitGeneralLiteralEasy
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitKernelOUScoreMeasurability ColdStartV13.VisitGeneralRawDerivativeEnergy
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitLiteralShiftedEasyTerm
open ColdStartV13.VisitMixedOperatorCoordinates ColdStartV13.VisitEasyMixedTerm
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section

variable {A I K : Type*} [MeasurableSpace A] [Fintype I] [Fintype K] [DecidableEq K]
local notation "E" => V I
local notation "F" => V K
local notation "Ω" => A×(E×E)
local notation "B" => EuclideanSpace.basisFun I ℝ

def markDerivative {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (κ : Kernel A E) (f : A×E → G) (t : ℝ→ℝ) (q : ℝ×Ω) : E →L[ℝ] G :=
  fderiv ℝ
    (ouMark (κ q.2.1) (fun y => integrableFibreMark κ f (q.2.1,y)) (t q.1))
    (observedPair (t q.1) q.2.2)

set_option maxHeartbeats 360000 in
theorem markDerivative_apply_measurable {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → G) (hfM : StronglyMeasurable f) (hf : Integrable f (ν ⊗ₘ κ))
    (t : ℝ→ℝ) (ht : Measurable t) (i : I) :
    Measurable (fun q : ℝ×Ω => markDerivative κ f t q (B i)) := by
  obtain ⟨hgM,hgi,_,_⟩ := integrableFibreMark_spec ν κ f hfM hf
  let O := fun q : ℝ×Ω => ((t q.1,q.2.1),observedPair (t q.1) q.2.2)
  have hO : Measurable O := by
    unfold O observedPair clock
    fun_prop
  have h := (kernel_ouMark_derivative_measurable κ (integrableFibreMark κ f) hgM hgi (B i)).comp hO
  simpa only [Function.comp_def,O,markDerivative] using h

set_option maxHeartbeats 900000 in
/-- Easy Appendix-B term on the actual chronological tape. Both derivative
integrabilities and their prices follow from the genuine high marks. -/
theorem literal_shifted_easy_term
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (U : A×E → E) (F₀ : A×E → F)
    (hUm : StronglyMeasurable U) (hFm : StronglyMeasurable F₀)
    (hU : MemLp U 2 (ν ⊗ₘ κ)) (hF : MemLp F₀ 2 (ν ⊗ₘ κ))
    {gain speed : ℝ→ℝ} {a v m : ℝ}
    (w : Window gain speed a v m) (ht : Measurable (time gain v))
    (N : ℝ×Ω → F →L[ℝ] E) (hNm : StronglyMeasurable N) (hN : ∀ q, ‖N q‖≤1)
    (Nderiv : ℝ×Ω → K×I → ℝ)
    (hNDm : ∀ k, Measurable (fun q => Nderiv q k)) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let μ := ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))
    let DU := fun q j i => markDerivative κ U (time gain v) q (B j) i
    let DF := fun q (ji : K×I) => markDerivative κ F₀ (time gain v) q (B ji.2) ji.1
    Integrable (fun q => sqEnergy (Nderiv q)) (ζ.prod μ) →
    (∫ p, |∫ z, pair (fun k => acted (coefficient (N (p,z))) (DU (p,z)) k + Nderiv (p,z) k)
      (DF (p,z)) ∂μ| ∂ζ) ≤
      (Real.sqrt (v^2/m/2)*Real.sqrt (∫ q, ‖U q‖^2 ∂ν ⊗ₘ κ) +
        Real.sqrt (∫ q, sqEnergy (Nderiv q) ∂ζ.prod μ)) *
      (Real.sqrt (v^2/m/2)*Real.sqrt (∫ q, ‖F₀ q‖^2 ∂ν ⊗ₘ κ)) := by
  intro ζ μ DU DF hND
  have hDUeq (q : ℝ×Ω) : (∑ i, ∑ j, (DU q j i)^2) = rawDerivativeEnergy κ U (time gain v) q :=
    hsSq_input_transposed (markDerivative κ U (time gain v) q)
  have hDFeq (q : ℝ×Ω) : sqEnergy (DF q) = rawDerivativeEnergy κ F₀ (time gain v) q :=
    hsSq_test_entries (markDerivative κ F₀ (time gain v) q)
  obtain ⟨hDUI,hDUB⟩ := raw_shifted_derivative_integrable ν κ U hUm hU w ht
  obtain ⟨hDFI,hDFB⟩ := raw_shifted_derivative_integrable ν κ F₀ hFm hF w ht
  have hDUm (j i : I) : Measurable (fun q => DU q j i) :=
    (PiLp.continuous_apply 2 (fun _ : I => ℝ) i).measurable.comp
      (markDerivative_apply_measurable ν κ U hUm (hU.integrable (by norm_num)) (time gain v) ht j)
  have hDFm (k : K×I) : Measurable (fun q => DF q k) :=
    (PiLp.continuous_apply 2 (fun _ : K => ℝ) k.1).measurable.comp
      (markDerivative_apply_measurable ν κ F₀ hFm (hF.integrable (by norm_num)) (time gain v) ht k.2)
  have h0 := kernel_operator_mixed_bound ζ (Kernel.const ℝ μ) N DU DF Nderiv hN hNm
    hDUm hDFm hNDm (by rw [Measure.compProd_const]; simpa only [hDUeq] using hDUI)
    (by rw [Measure.compProd_const]; simpa only [hDFeq] using hDFI)
    (by rwa [Measure.compProd_const])
  simp only [Kernel.const_apply,Measure.compProd_const,hDUeq,hDFeq] at h0
  have hcoef : 0≤v^2/m/2 := by positivity [w.rate]
  have hsqrt (r : ℝ) : Real.sqrt (v^2/m/2*r) = Real.sqrt (v^2/m/2)*Real.sqrt r :=
    Real.sqrt_mul hcoef r
  have hUL := Real.sqrt_le_sqrt hDUB
  have hFL := Real.sqrt_le_sqrt hDFB
  rw [hsqrt] at hUL hFL
  exact h0.trans (mul_le_mul (add_le_add hUL (le_refl _)) hFL (Real.sqrt_nonneg _) (by positivity))

#print axioms literal_shifted_easy_term
end
end ColdStartV13.VisitGeneralLiteralEasy
