import ColdStartV13.VisitRetainedWeightJensen
import ColdStartV13.VisitLiteralShiftedEasyGramTerm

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
/-- The literal easy part of Lemma `mult`: the differentiated-matrix
position Gram energy comes from the higher score by retained Jensen. -/
theorem literal_shifted_easy_gram_priced
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (U : A×E → E) (F₀ : A×E → F)
    (hUm : StronglyMeasurable U) (hFm : StronglyMeasurable F₀)
    (hU : MemLp U 2 (ν ⊗ₘ κ)) (hF : MemLp F₀ 2 (ν ⊗ₘ κ))
    {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hbv : a+1<v)
    (N : ℝ×Ω → F →L[ℝ] E) (hNm : StronglyMeasurable N) (hN : ∀ q, ‖N q‖≤1)
    (DN : Ω → I → F →L[ℝ] E) (w : ℝ×Ω → E)
    (hDN : ∀ i, StronglyMeasurable (fun q => DN q i))
    (hw : StronglyMeasurable w) (wHi : Ω → E)
    (M : ℝ → MeasurableSpace Ω) (θ : ℝ → ℝ) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let μ := ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))
    let DU := fun q j i => physicalMarkDerivative κ U c v q (B j) i
    let DF := fun q (ji : K×I) => physicalMarkDerivative κ F₀ c v q (B ji.2) ji.1
    let Nderiv := fun q => differentiated (fun i => coefficient (DN q.2 i)) (fun j => w q j)
    let Hhi := fun q => ∑ i, inner ℝ ((DN q i) ((DN q i).adjoint (wHi q))) (wHi q)
    Integrable wHi μ →
    (∀ i, MemLp (fun q => (DN q i).adjoint (wHi q)) 2 μ) →
    (∀ i, StronglyMeasurable (fun z : ℝ×Ω => (DN z.2 i).adjoint (w z))) →
    (∀ i, ∀ᵐ p ∂ζ, StronglyMeasurable[M p] (fun q => (DN q i).adjoint)) →
    (∀ᵐ p ∂ζ, |θ p| ≤ 1) →
    (∀ᵐ p ∂ζ, (fun q => w (p,q)) =ᵐ[μ] fun q => θ p • μ[wHi | M p] q) →
    (∫ p, |∫ z, pair (fun k => acted (coefficient (N (p,z))) (DU (p,z)) k + Nderiv (p,z) k)
      (DF (p,z)) ∂μ| ∂ζ) ≤
      (2*v*Real.sqrt (∫ q, ‖U q‖^2 ∂ν ⊗ₘ κ) +
        Real.sqrt (∫ q, Hhi q ∂μ)) *
      (2*v*Real.sqrt (∫ q, ‖F₀ q‖^2 ∂ν ⊗ₘ κ)) := by
  intro ζ μ DU DF Nderiv Hhi hwHi hNorm hJoint hRet hθ hProj
  have : IsProbabilityMeasure ζ := by
    constructor
    simp [ζ, Measure.restrict_apply, Real.volume_Icc]
  have hPrice := ColdStartV13.VisitRetainedWeightJensen.unit_window_retained_gram
    ζ DN wHi hwHi hNorm w hJoint M θ hRet hθ hProj
  have hSmall := literal_shifted_easy_gram_term ν κ U F₀ hUm hFm hU hF hc₀ hc₁ ha
    (show a≤a+1 by linarith) hbv N hNm hN (fun q i => DN q.2 i) w
    (fun i => (hDN i).comp_measurable measurable_snd) hw hPrice.1
  have hv : 0 ≤ v := by linarith
  exact hSmall.trans <| mul_le_mul_of_nonneg_right
    (add_le_add (le_refl _) (Real.sqrt_le_sqrt hPrice.2)) (by positivity)

end
end ColdStartV13.VisitLiteralShiftedEasyTerm
