import ColdStartV13.VisitLiteralShiftedEasyTerm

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

set_option maxHeartbeats 900000 in
/-- Easy Appendix-B term with the exact differentiated-operator Gram
field on the actual chronological raw tape. -/
theorem literal_shifted_easy_gram_term
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (U : A×E → E) (F₀ : A×E → F)
    (hUm : StronglyMeasurable U) (hFm : StronglyMeasurable F₀)
    (hU : MemLp U 2 (ν ⊗ₘ κ)) (hF : MemLp F₀ 2 (ν ⊗ₘ κ))
    {c a b v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hb : a≤b) (hbv : b<v)
    (N : ℝ×Ω → F →L[ℝ] E) (hNm : StronglyMeasurable N) (hN : ∀ q, ‖N q‖≤1)
    (DN : (ℝ×Ω) → I → F →L[ℝ] E) (w : ℝ×Ω → E)
    (hDN : ∀ i, StronglyMeasurable (fun q => DN q i))
    (hw : StronglyMeasurable w) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a b)
    let μ := ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))
    let DU := fun q j i => physicalMarkDerivative κ U c v q (B j) i
    let DF := fun q (ji : K×I) => physicalMarkDerivative κ F₀ c v q (B ji.2) ji.1
    let Nderiv := fun q => differentiated (fun i => coefficient (DN q i)) (fun j => w q j)
    let H := fun q => ∑ i, inner ℝ ((DN q i) ((DN q i).adjoint (w q))) (w q)
    Integrable H (ζ.prod μ) →
    (∫ p, |∫ z, pair (fun k => acted (coefficient (N (p,z))) (DU (p,z)) k + Nderiv (p,z) k)
      (DF (p,z)) ∂μ| ∂ζ) ≤
      (2*v*Real.sqrt (∫ q, ‖U q‖^2 ∂ν ⊗ₘ κ) +
        Real.sqrt (∫ q, H q ∂ζ.prod μ)) *
      (2*v*Real.sqrt (∫ q, ‖F₀ q‖^2 ∂ν ⊗ₘ κ)) := by
  intro ζ μ DU DF Nderiv H hH
  have hEq (q : ℝ×Ω) : sqEnergy (Nderiv q) = H q :=
    differentiated_energy_eq_gram (DN q) (w q)
  have hNM (k : K×I) : Measurable (fun q => Nderiv q k) := by
    unfold Nderiv differentiated
    apply Finset.measurable_sum
    intro j _
    have hC : Continuous (fun n : F →L[ℝ] E => coefficient n j k.1) := by
      unfold coefficient
      exact (PiLp.continuous_apply 2 (fun _ : I => ℝ) j).comp
        (continuous_id.clm_apply continuous_const)
    have h₁ := (hC.comp_stronglyMeasurable (hDN k.2)).measurable
    have h₂ := ((PiLp.continuous_apply 2 (fun _ : I => ℝ) j).comp_stronglyMeasurable hw).measurable
    exact h₁.mul h₂
  have hND : Integrable (fun q => sqEnergy (Nderiv q)) (ζ.prod μ) := by
    simpa only [hEq] using hH
  have hB := literal_shifted_easy_term ν κ U F₀ hUm hFm hU hF hc₀ hc₁ ha hb hbv N hNm hN Nderiv hNM hND
  simpa only [hEq] using hB



end
end ColdStartV13.VisitLiteralShiftedEasyTerm
