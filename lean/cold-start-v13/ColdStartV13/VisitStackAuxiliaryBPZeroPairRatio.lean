import ColdStartV13.VisitFreshPullback
import ColdStartV13.VisitArrayConditioning
import ColdStartV13.GaussianConvolution
import Mathlib.LinearAlgebra.Determinant

namespace ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitFreshPullback
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo ColdStartV13.GaussianPosterior
open ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
open private pos_normalizer from ColdStartV13.GaussianObservation
open private gaussianPDF'_pos from ColdStartV13.VisitFreshPullback
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

def heat (μ : Measure X) (r : ℝ) (x : X) := prefactor X r*normalizer μ r x

theorem heat_pos (μ : Measure X) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0<r) (x : X) :
    0<heat μ r x := by
  have h := pos_normalizer μ r x
  unfold heat prefactor
  positivity

/-- The thermal density in this exact factorization is the
manuscript target potential, at the same physical radius. -/
theorem heat_reference (μ : Measure X) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0<r) (x : X) :
    heat μ r x=Real.exp (-GaussianConvolution.smoothedPotential μ r x) := by
  unfold GaussianConvolution.smoothedPotential
  have he : (((Real.sqrt (2*Real.pi*r^2))⁻¹)^Module.finrank ℝ X)*
      (∫ a,Real.exp (-‖x-a‖^2/(2*r^2)) ∂μ)=heat μ r x := by
    unfold heat prefactor normalizer weight
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro a
    change Real.exp (-‖x-a‖^2/(2*r^2))=Real.exp (-‖a-x‖^2/(2*r^2))
    rw [norm_sub_rev x a]
  rw [he,neg_neg,Real.exp_log (heat_pos μ hr x)]

theorem zero_weight (μ : Measure X) [IsProbabilityMeasure μ] (x : X) {r : ℝ} (hr : 0<r) (z : B) :
    pairForceWeight μ x r 0 0 z=1 := by
  have hG : gainNorm 0 0=0 := by norm_num [gainNorm]
  have hS : noiseScale 0 0=1 := by norm_num [noiseScale,hG]
  have hp : 0<prefactor X r*normalizer μ r x := by
    have h := pos_normalizer μ r x
    unfold prefactor
    positivity
  unfold pairForceWeight forceWeight
  simp only [hG,hS,mul_one,shiftedCenter,mul_zero,zero_smul,add_zero]
  exact div_self hp.ne'

section AnyBlock
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

omit [FiniteDimensional ℝ S] [BorelSpace S] in
theorem inverse_det (e : S≃ᵐS) (a : S)
    (h : DifferentiableAt ℝ e a) (hi : DifferentiableAt ℝ e.symm (e a)) :
    let D := (fderiv ℝ e a).det
    D≠0 ∧ (fderiv ℝ e.symm (e a)).det=D⁻¹ := by
  intro D
  have H := fderiv_comp a hi h
  rw [show (⇑e.symm) ∘ (⇑e)=id from funext e.symm_apply_apply,fderiv_id] at H
  have hd := congrArg (fun K : S→L[ℝ]S=>LinearMap.det K.toLinearMap) H
  change LinearMap.det (LinearMap.id : S→ₗ[ℝ]S)=
    LinearMap.det ((fderiv ℝ e.symm (e a)).toLinearMap.comp (fderiv ℝ e a).toLinearMap) at hd
  rw [LinearMap.det_id,LinearMap.det_comp] at hd
  change 1=(fderiv ℝ e.symm (e a)).det*D at hd
  refine ⟨fun hD=>?_,(inv_eq_of_mul_eq_one_left hd.symm).symm⟩
  rw [hD,mul_zero] at hd
  exact one_ne_zero hd

omit [FiniteDimensional ℝ S] [BorelSpace S] in
/-- This recovers the inverse determinant with its literal absolute
value. The proof needs no separate global orientation hypothesis. -/
theorem row_log (p q : S→ℝ) (e : S≃ᵐS) (a : S)
    (h : DifferentiableAt ℝ e a) (hi : DifferentiableAt ℝ e.symm (e a))
    (hp : 0<p a) (hq : 0<q (e a)) :
    VisitFreshPullback.chartLog p q e (fderiv ℝ e) a=
      Real.log |(fderiv ℝ e.symm (e a)).det| + Real.log (p a)-Real.log (q (e a)) := by
  obtain ⟨hD,hInv⟩ := inverse_det e a h hi
  unfold VisitFreshPullback.chartLog
  rw [Real.log_div hp.ne' (mul_ne_zero hq.ne' hD),Real.log_mul hq.ne' hD,
    hInv,abs_inv,Real.log_inv,Real.log_abs]
  ring
end AnyBlock

/-- Scalar initial reference at its exact physical gain. The target is
the heat reference at the sheared point, not the old x or a new law. -/
theorem root (μ : Measure X) [IsProbabilityMeasure μ] (x : X) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (e : X≃ᵐX) (a : X) (h : DifferentiableAt ℝ e a) (hi : DifferentiableAt ℝ e.symm (e a)) :
    let r := Real.sqrt (1-t^2)
    VisitFreshPullback.chartLog gaussianPDF' (fun z=>gaussianPDF' z*forceWeight μ x 1 t r z) e (fderiv ℝ e) a=
      Real.log |(fderiv ℝ e.symm (e a)).det| + 
       (Real.log (gaussianPDF' a)-Real.log (gaussianPDF' (e a)))+
       (Real.log (heat μ 1 x)-Real.log (heat μ r (x+t • e a))) := by
  intro r
  have he : forceWeight μ x 1 t r (e a)=
      heat μ r (x+t • e a)/heat μ 1 x := by
    simp only [heat,forceWeight,shiftedCenter,one_mul]
  have hr : 0<r := Real.sqrt_pos.mpr
    (by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  have hOld := heat_pos μ (by norm_num : 0<(1:ℝ)) x
  have hNew := heat_pos μ hr (x+t • e a)
  have hw : 0<forceWeight μ x 1 t r (e a) := by
    rw [he]
    exact div_pos hNew hOld
  rw [row_log _ _ e a h hi (gaussianPDF'_pos a) (mul_pos (gaussianPDF'_pos _) hw),
    Real.log_mul (gaussianPDF'_pos _).ne' hw.ne',he,Real.log_div hNew.ne' hOld.ne']
  ring

/-- For the actual full-tree Φ₁⁰ local row, the heat tilt is *exactly*
one, and the remaining log defect is the literal inverse determinant
and Gaussian ratio. This directly consumes the native determinant
product, without introducing a substitute local reference. -/
theorem actual (μ : Measure X) [IsProbabilityMeasure μ] (x : X) {r : ℝ} (hr : 0<r)
    (e : B≃ᵐB) (a : B) (h : DifferentiableAt ℝ e a) (hi : DifferentiableAt ℝ e.symm (e a)) :
    VisitFreshPullback.chartLog gaussianPairPDF (fun z=>gaussianPairPDF z*pairForceWeight μ x r 0 0 z) e (fderiv ℝ e) a=
      Real.log |(fderiv ℝ e.symm (e a)).det| + 
        Real.log (gaussianPairPDF a)-Real.log (gaussianPairPDF (e a)) := by
  have hp (z : B) : 0<gaussianPairPDF z := mul_pos (gaussianPDF'_pos _) (gaussianPDF'_pos _)
  have hq : 0<gaussianPairPDF (e a)*pairForceWeight μ x r 0 0 (e a) := by
    rw [zero_weight μ x hr,mul_one]
    exact hp _
  rw [row_log _ _ e a h hi (hp a) hq,zero_weight μ x hr,mul_one]

end
end ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio
#print axioms ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio.heat_reference
#print axioms ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio.zero_weight
#print axioms ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio.row_log
#print axioms ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio.root
#print axioms ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio.actual
