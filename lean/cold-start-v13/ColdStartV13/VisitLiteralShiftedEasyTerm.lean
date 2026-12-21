import ColdStartV13.VisitRawShiftedDerivativeEnergy
import ColdStartV13.VisitMixedOperatorCoordinates
import ColdStartV13.VisitGramGeometry

namespace ColdStartV13.VisitLiteralShiftedEasyTerm
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitKernelOUScoreMeasurability ColdStartV13.VisitRawShiftedDerivativeEnergy
open ColdStartV13.VisitMixedOperatorCoordinates ColdStartV13.VisitEasyMixedTerm
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section

variable {A I K : Type*} [MeasurableSpace A] [Fintype I] [Fintype K] [DecidableEq K]
local notation "E" => V I
local notation "F" => V K
local notation "Ω" => A×(E×E)
local notation "B" => EuclideanSpace.basisFun I ℝ

def physicalMarkDerivative {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (κ : Kernel A E) (f : A×E → G) (c v : ℝ) (q : ℝ×Ω) : E →L[ℝ] G :=
  fderiv ℝ
    (ouMark (κ q.2.1) (fun y => integrableFibreMark κ f (q.2.1,y)) (ouPrecisionClock c v q.1))
    (observedPair (ouPrecisionClock c v q.1) q.2.2)

theorem physicalMarkDerivative_apply_measurable {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → G) (hfM : StronglyMeasurable f) (hf : Integrable f (ν ⊗ₘ κ))
    (c v : ℝ) (i : I) :
    Measurable (fun q : ℝ×Ω => physicalMarkDerivative κ f c v q (B i)) := by
  obtain ⟨hgM,hgi,_,_⟩ := integrableFibreMark_spec ν κ f hfM hf
  have ht : Measurable (ouPrecisionClock c v) := by
    unfold ouPrecisionClock ColdStartV13.VisitSparePrecisionSpeed.spareLogGain
      ColdStartV13.VisitSparePrecisionSpeed.spareVariance
    fun_prop
  let O := fun q : ℝ×Ω => ((ouPrecisionClock c v q.1,q.2.1),observedPair (ouPrecisionClock c v q.1) q.2.2)
  have hO : Measurable O := by
    unfold O observedPair clock
    fun_prop
  have hMC := (kernel_ouMark_derivative_measurable κ (integrableFibreMark κ f) hgM hgi (B i)).comp hO
  simpa only [Function.comp_def, O, physicalMarkDerivative] using hMC

theorem hsSq_basis {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [CompleteSpace G] (D : E →L[ℝ] G) :
    (∑ i, ‖D (B i)‖^2) = ColdStartV13.GaussianHilbertSchmidt.hsSq D := by
  have h₁ := ColdStartV13.VisitGramGeometry.hs_adjoint B (stdOrthonormalBasis ℝ G) D
  have h₂ := ColdStartV13.VisitGramGeometry.hs_adjoint (stdOrthonormalBasis ℝ E) (stdOrthonormalBasis ℝ G) D
  exact h₁.symm.trans h₂

theorem hsSq_input_transposed (D : E →L[ℝ] E) :
    (∑ i, ∑ j, (D (B j) i)^2) = ColdStartV13.GaussianHilbertSchmidt.hsSq D := by
  rw [Finset.sum_comm,← hsSq_basis]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]

omit [DecidableEq K] in
theorem hsSq_test_entries (D : E →L[ℝ] F) :
    sqEnergy (fun k : K×I => D (B k.2) k.1) = ColdStartV13.GaussianHilbertSchmidt.hsSq D := by
  unfold sqEnergy
  rw [Fintype.sum_prod_type,Finset.sum_comm,← hsSq_basis]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]

set_option maxHeartbeats 900000 in
/-- Easy Appendix-B term on the actual chronological tape. Both derivative
integrabilities and their prices follow from the genuine high marks. -/
theorem literal_shifted_easy_term
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (U : A×E → E) (F₀ : A×E → F)
    (hUm : StronglyMeasurable U) (hFm : StronglyMeasurable F₀)
    (hU : MemLp U 2 (ν ⊗ₘ κ)) (hF : MemLp F₀ 2 (ν ⊗ₘ κ))
    {c a b v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hb : a≤b) (hbv : b<v)
    (N : ℝ×Ω → F →L[ℝ] E) (hNm : StronglyMeasurable N) (hN : ∀ q, ‖N q‖≤1)
    (Nderiv : ℝ×Ω → K×I → ℝ)
    (hNDm : ∀ k, Measurable (fun q => Nderiv q k)) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a b)
    let μ := ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))
    let DU := fun q j i => physicalMarkDerivative κ U c v q (B j) i
    let DF := fun q (ji : K×I) => physicalMarkDerivative κ F₀ c v q (B ji.2) ji.1
    Integrable (fun q => sqEnergy (Nderiv q)) (ζ.prod μ) →
    (∫ p, |∫ z, pair (fun k => acted (coefficient (N (p,z))) (DU (p,z)) k + Nderiv (p,z) k)
      (DF (p,z)) ∂μ| ∂ζ) ≤
      (2*v*Real.sqrt (∫ q, ‖U q‖^2 ∂ν ⊗ₘ κ) +
        Real.sqrt (∫ q, sqEnergy (Nderiv q) ∂ζ.prod μ)) *
      (2*v*Real.sqrt (∫ q, ‖F₀ q‖^2 ∂ν ⊗ₘ κ)) := by
  intro ζ μ DU DF hND
  have hDUeq (q : ℝ×Ω) : (∑ i, ∑ j, (DU q j i)^2) = rawDerivativeEnergy κ U c v q :=
    hsSq_input_transposed (physicalMarkDerivative κ U c v q)
  have hDFeq (q : ℝ×Ω) : sqEnergy (DF q) = rawDerivativeEnergy κ F₀ c v q :=
    hsSq_test_entries (physicalMarkDerivative κ F₀ c v q)
  obtain ⟨hDUI,hDUB⟩ := raw_shifted_derivative_integrable ν κ U hUm hU hc₀ hc₁ ha hb hbv
  obtain ⟨hDFI,hDFB⟩ := raw_shifted_derivative_integrable ν κ F₀ hFm hF hc₀ hc₁ ha hb hbv
  have hDUm (j i : I) : Measurable (fun q => DU q j i) :=
    (PiLp.continuous_apply 2 (fun _ : I => ℝ) i).measurable.comp
      (physicalMarkDerivative_apply_measurable ν κ U hUm (hU.integrable (by norm_num)) c v j)
  have hDFm (k : K×I) : Measurable (fun q => DF q k) :=
    (PiLp.continuous_apply 2 (fun _ : K => ℝ) k.1).measurable.comp
      (physicalMarkDerivative_apply_measurable ν κ F₀ hFm (hF.integrable (by norm_num)) c v k.2)
  have h0 := kernel_operator_mixed_bound ζ (Kernel.const ℝ μ) N DU DF Nderiv hN hNm
    hDUm hDFm hNDm (by rw [Measure.compProd_const]; simpa only [hDUeq] using hDUI)
    (by rw [Measure.compProd_const]; simpa only [hDFeq] using hDFI)
    (by rwa [Measure.compProd_const])
  simp only [Kernel.const_apply,Measure.compProd_const,hDUeq,hDFeq] at h0
  have hv : 0≤v := by linarith
  have hsqrt (r : ℝ) : Real.sqrt (4*v^2*r) = 2*v*Real.sqrt r := by
    rw [Real.sqrt_mul (by positivity),show 4*v^2=(2*v)^2 by ring,Real.sqrt_sq (by positivity)]
  have hUL := Real.sqrt_le_sqrt hDUB
  have hFL := Real.sqrt_le_sqrt hDFB
  rw [hsqrt] at hUL hFL
  exact h0.trans (mul_le_mul (add_le_add hUL (le_refl _)) hFL (Real.sqrt_nonneg _) (by positivity))

end
end ColdStartV13.VisitLiteralShiftedEasyTerm
