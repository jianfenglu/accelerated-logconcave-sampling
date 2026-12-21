
import ColdStartV13.VisitRetainedArrayBayes
import ColdStartV13.VisitSubarrayCoordinates
import ColdStartV13.VisitSpareSubarray
import ColdStartV13.VisitSpareAttenuation
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! The physical kept rows of the full-precision source, not a new
conditional model: keep the literal array coordinates and identify the
rank-one retained representation by the exact Gaussian covariance. -/
namespace ColdStartV13.VisitActualRetainedSubarrayBayes
open MeasureTheory ProbabilityTheory Real InnerProductSpace ContinuousLinearMap Finset
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitFullArraySpareDerivative
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitArrayConditioning
open ColdStartV13.GaussianSobolev (V)
open private retained_residual_char from ColdStartV13.VisitSpareSubarray
open private adjoint_smul_real from ColdStartV13.VisitSpareAttenuation
open scoped ENNReal InnerProduct RealInnerProductSpace
noncomputable section
variable {I : Type*} [Fintype I]
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => (stdGaussian X)
local notation "Γ" => (stdGaussian Y)

theorem actual_kept_row_law (Q : X→L[ℝ]E) (R : E→L[ℝ]Y) (J : X→L[ℝ]Y)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X)
    (hR : R.comp R.adjoint=ContinuousLinearMap.id ℝ Y)
    (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {b : ℝ} (hb : b^2≤1) (hcol : R.comp Q=b • J) (P : X) :
    (stdGaussian E).map (fun z => R (replaceProjection Q P z)) =
      ((Γ).prod γ).map (canonicalGainSample J b √(1-b^2) P) := by
  let A := fun t : Y => t+b • J P
  let σ := √(1-b^2)
  have hOld : (fun z => R (replaceProjection Q P z)) = A ∘ (R.comp (remainder Q)) := by
    funext z
    rw [replaceProjection_split,map_add]
    change R (remainder Q z)+(R.comp Q) P = R (remainder Q z)+b • J P
    rw [hcol,smul_apply]
  have hNew : canonicalGainSample J b √(1-b^2) P =
      fun z => remainder J z.1 + (σ • J) z.2+b • J P := by
    funext z
    simp only [canonicalGainSample,map_add,map_smul,smul_apply]
    abel
  rw [hOld,← Measure.map_map (by unfold A; fun_prop) (R.comp (remainder Q)).continuous.measurable,hNew]
  apply Measure.ext_of_charFun
  funext t
  change charFun (((stdGaussian E).map (R.comp (remainder Q))).map (fun y => y+b • J P)) t =
    charFun (((Γ).prod γ).map (fun z : Y×X => remainder J z.1 + (σ • J) z.2+b • J P)) t
  rw [charFun_map_add_const,retained_residual_char Q R hQ hR,gaussianAffine_char]
  congr 3
  rw [hcol,adjoint_smul_real,smul_apply,remainder_selfAdjoint,adjoint_smul_real,smul_apply]
  norm_cast
  rw [remainder_normSq J hJ]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [show σ^2=1-b^2 from Real.sq_sqrt (sub_nonneg.mpr hb)]
  ring

def keptSourceJoint (μ : Measure X) (Q : X→L[ℝ]E) (R : E→L[ℝ]Y) : Measure (Y×X) :=
  (μ.prod (stdGaussian E)).map (fun z => (R (replaceProjection Q z.1 z.2),z.1))

instance keptSourceJoint_probability (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : X→L[ℝ]E) (R : E→L[ℝ]Y) :
    IsProbabilityMeasure (keptSourceJoint μ Q R) := by
  unfold keptSourceJoint
  exact (Measure.isProbabilityMeasure_map_iff (by unfold replaceProjection; fun_prop)).mpr inferInstance

set_option maxHeartbeats 1000000 in
theorem actual_kept_joint_law (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : X→L[ℝ]E) (R : E→L[ℝ]Y) (J : X→L[ℝ]Y)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X)
    (hR : R.comp R.adjoint=ContinuousLinearMap.id ℝ Y)
    (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {b : ℝ} (hb : b^2≤1) (hcol : R.comp Q=b • J) :
    keptSourceJoint μ Q R = sourceRetainedJoint μ J b := by
  let f0 := fun z : X×E => (R (replaceProjection Q z.1 z.2),z.1)
  let f1 := fun z : (X×X)×Y => (replaceProjection J (b • z.1.1+√(1-b^2) • z.1.2) z.2,z.1.1)
  have h0 : Measurable f0 := by unfold f0 replaceProjection; fun_prop
  have h1 : Measurable f1 := by unfold f1 replaceProjection; fun_prop
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ z, f z ∂(μ.prod (stdGaussian E)).map f0) =
    (∫⁻ z, f z ∂((μ.prod γ).prod Γ).map f1)
  have hF0 : Measurable (fun z => f (f0 z)) := hf.comp h0
  have hF1 : Measurable (fun z => f (f1 z)) := hf.comp h1
  rw [lintegral_map hf h0,lintegral_map hf h1,
    lintegral_prod (fun z => f (f0 z)) hF0.aemeasurable,
    lintegral_prod (fun z => f (f1 z)) hF1.aemeasurable,
    lintegral_prod _ hF1.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro P
  let g := fun A : Y => f (A,P)
  have hg : Measurable g := hf.comp (measurable_id.prodMk measurable_const)
  have hf0 : Measurable (fun z : E => R (replaceProjection Q P z)) := by unfold replaceProjection; fun_prop
  have hf1 : Measurable (canonicalGainSample J b √(1-b^2) P) := by unfold canonicalGainSample; fun_prop
  have h := congrArg (fun ν : Measure Y => ∫⁻ z,g z ∂ν) (actual_kept_row_law Q R J hQ hR hJ hb hcol P)
  have hG1 : Measurable (fun z : Y×X => g (canonicalGainSample J b √(1-b^2) P z)) := hg.comp hf1
  rw [lintegral_map hg hf0,lintegral_map hg hf1,
    lintegral_prod_symm (fun z => g (canonicalGainSample J b √(1-b^2) P z)) hG1.aemeasurable] at h
  change (∫⁻ z : E,f (R (replaceProjection Q P z),P) ∂stdGaussian E) =
    ∫⁻ w : X, ∫⁻ z : Y, f (replaceProjection J (b • P+√(1-b^2) • w) z,P) ∂Γ ∂γ
  refine h.trans ?_
  exact lintegral_congr fun w => lintegral_congr fun z => by
    change f (canonicalGainSample J b √(1-b^2) P (z,w),P) = _
    rw [canonicalGainSample,replaceProjection_split]

theorem actual_kept_condKernel (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : X→L[ℝ]E) (R : E→L[ℝ]Y) (J : X→L[ℝ]Y)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X)
    (hR : R.comp R.adjoint=ContinuousLinearMap.id ℝ Y)
    (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {b : ℝ} (hb : b^2<1) (hcol : R.comp Q=b • J) :
    ∀ᵐ A ∂(keptSourceJoint μ Q R).fst,
      (keptSourceJoint μ Q R).condKernel A=retainedPrior μ b (J.adjoint A) := by
  let K := posteriorReadKernel μ J b
  let : IsMarkovKernel K := posteriorReadKernel_markov μ J hb
  have h := actual_kept_joint_law μ Q R J hQ hR hJ hb.le hcol
  have hm := congrArg Measure.fst h
  have hD : keptSourceJoint μ Q R = (keptSourceJoint μ Q R).fst ⊗ₘ K := by
    refine h.trans ((source_retained_joint_disintegrates μ J hJ hb).trans ?_)
    rw [hm]
  exact (eq_condKernel_of_measure_eq_compProd K hD).mono fun A e =>
    e.symm.trans (posteriorReadKernel_apply μ J b A)

section Coordinates

theorem physical_kept_subarray_condKernel {p d n : ℕ} (hp : 1≤p) (H : ℕ) (g₁ g₂ : ℝ)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (i : Fin n ↪ Fin (actualCount p H)) {b : ℝ} (hb₀ : 0<b) (hb : b^2<1)
    (hMass : b^2=∑ k,(actualDirection p H g₁ g₂ (i k))^2) :
    let e := actualDirection p H g₁ g₂
    let Q := lift (d:=d) e
    let R := keep (d:=d) i
    let J := lift (d:=d) (fun k => e (i k)/b)
    ∀ᵐ A ∂(keptSourceJoint μ Q R).fst,
      (keptSourceJoint μ Q R).condKernel A = retainedPrior μ b (J.adjoint A) := by
  intro e Q R J
  have he : ∑ k,e k ^ 2=1 := actualDirection_unit_sum hp H g₁ g₂
  have hJ : ∑ k,(e (i k)/b)^2=1 := by
    have hM : (∑ k,(e (i k))^2)=b^2 := hMass.symm
    simp_rw [div_pow]
    rw [← Finset.sum_div,hM,div_self (pow_ne_zero _ hb₀.ne')]
  have hcol : R.comp Q=b • J := by
    change (keep i).comp (lift e)=b • lift (fun k => e (i k)/b)
    rw [keep_lift]
    ext x k
    simp only [lift_apply,smul_apply,PiLp.smul_apply,smul_eq_mul]
    field_simp [hb₀.ne']
  exact actual_kept_condKernel μ Q R J (lift_isometry e he) (keep_coisometry i)
    (lift_isometry _ hJ) hb hcol

end Coordinates
end
end ColdStartV13.VisitActualRetainedSubarrayBayes
