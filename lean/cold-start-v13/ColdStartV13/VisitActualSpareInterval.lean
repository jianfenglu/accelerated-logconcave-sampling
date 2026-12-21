import ColdStartV13.VisitFullMomentumHeatScore
import ColdStartV13.VisitSourceSpareScoreProjection
import ColdStartV13.VisitRetainedOUTimeBudget
import ColdStartV13.VisitFullArraySpareDerivative

/-! Fixed-retained-fibre precision budget: the upper mark and lower
derivative are the actual physical spare score, not an arbitrary mark. -/
namespace ColdStartV13.VisitActualSpareInterval
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.VisitSourceSpareScoreProjection ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumClock
open ColdStartV13.RetainedWarmLikelihood (ell)
open ColdStartV13.VisitFullArraySpareDerivative ColdStartV13.VisitSourceSpareFibreLaw
open ColdStartV13.VisitSpareMehlerMark
open ColdStartV13.VisitMomentumSemigroup
open ColdStartV13.GaussianHilbertSchmidt ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open scoped ENNReal
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "Γ" => (stdGaussian X)

theorem actual_spare_covector_memLp (ν : Measure X) [IsProbabilityMeasure ν]
    {c v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (hv : 10≤v)
    (hK : klDiv ν Γ≠∞) (u : X) :
    MemLp (fun y => spareCovector ν c v y u) 2 (physicalMomentumLaw ν c v) := by
  let b := absoluteGain c v
  let q := b^2/(1-b^2)
  let R := Real.sqrt (1-c)
  have hb : 0<b := physical_gain_positive hc₀ hc₁ hv
  have hv0 : 0<v := by linarith
  have hb₁ : 0<1-b^2 :=
    (show 0<(1:ℝ)/(2*v) by positivity).trans_le
      (physical_noise_lower hc₀ hc₁ hv)
  have hq : 0<q := div_pos (sq_pos_of_pos hb) hb₁
  have hbq : precisionGain q=b := by
    unfold precisionGain
    rw [show q/(1+q)=b^2 by dsimp [q]; field_simp [hb₁.ne']; ring,
      Real.sqrt_sq hb.le]
  have hLaw : physicalMomentumLaw ν c v = RetainedWarmLikelihood.retainedLaw ν (precisionGain q) := by
    rw [hbq]
    exact physical_law_is_absolute_observation ν c v
  rw [hLaw]
  have hM := (actual_precision_score_energy ν hq hK).1
  have hEval := (ContinuousLinearMap.apply ℝ ℝ u).comp_memLp' hM
  have hR : 0<R := Real.sqrt_pos.mpr (by linarith)
  have hr : √(spareVariance c v)=R*b := by
    change √(spareVariance c v)=R*(√(spareVariance c v)/R)
    field_simp [hR.ne']
  have hf : (fun y => spareCovector ν c v y u) =
      (fun y => R⁻¹ • ((ContinuousLinearMap.apply ℝ ℝ u) ∘ normalizedMomentumScore ν q) y) := by
    funext y
    unfold spareCovector normalizedMomentumScore
    simp only [hbq,hr,div_eq_mul_inv,Function.comp_apply,ContinuousLinearMap.apply_apply,
      smul_apply,smul_eq_mul,mul_inv_rev]
    ring
  rw [hf]
  exact hEval.const_smul R⁻¹

def normalizedSpareDerivative (ν : Measure X) (c p : ℝ) (u y : X) : X →L[ℝ] ℝ :=
  (√(spareVariance c p))⁻¹ • fderiv ℝ (fun z => spareCovector ν c p z u) y

theorem hsSq_normalizedSpareDerivative_le (ν : Measure X) {c p : ℝ} (hc₀ : 0≤c)
    (hc₁ : c≤1/128) (hp : 10≤p) (u y : X) :
    hsSq (normalizedSpareDerivative ν c p u y) ≤
      2*hsSq (fderiv ℝ (fun z => spareCovector ν c p z u) y) := by
  have hb := (spare_variance_bounds hc₀ hc₁ hp).1
  have hr : 0<spareVariance c p := by linarith
  have hR : 0<√(spareVariance c p) := Real.sqrt_pos.mpr hr
  have hL : (√(spareVariance c p))⁻¹^2 ≤ 2 := by
    rw [inv_pow,Real.sq_sqrt hr.le,inv_eq_one_div]
    exact (div_le_iff₀ hr).mpr (by linarith)
  unfold normalizedSpareDerivative hsSq
  simp only [smul_apply,smul_eq_mul,norm_mul,mul_pow,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
  rw [← Finset.mul_sum]
  gcongr

/-- Eq. (priceOU)'s local interval step with an actual scalar test direction
of the fixed retained PSD weight (e.g. one column of H^(1/2)).
The finite retained-conditional KL supplies square integrability.
No averaging, endpoint extension, or global price is presumed. -/
theorem actual_spare_precision_interval (ν : Measure X) [IsProbabilityMeasure ν]
    {c a b v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hb : a≤b) (hbv : b<v)
    (hK : klDiv ν Γ≠∞) (u : X) :
    (∫⁻ p in Icc a b, ∫⁻ y,
      ENNReal.ofReal (hsSq (normalizedSpareDerivative ν c p u y)) ∂(physicalMomentumLaw ν c p)) ≤
      ENNReal.ofReal (8*v^2) * ENNReal.ofReal
        (∫ y, ‖spareCovector ν c v y u‖^2 ∂(physicalMomentumLaw ν c v)) := by
  let κ := physicalMomentumLaw ν c v
  let f := fun y => spareCovector ν c v y u
  let g := fun t : ℝ => ∫⁻ z : X×X,
    ENNReal.ofReal (2*hsSq (fderiv ℝ (ouMark κ f t) (observedPair t z))) ∂(κ.prod Γ)
  let : IsProbabilityMeasure κ := by
    have hK' : κ=RetainedWarmLikelihood.retainedLaw ν (absoluteGain c v) :=
      physical_law_is_absolute_observation ν c v
    rw [hK']
    unfold RetainedWarmLikelihood.retainedLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hv : 10≤v := ha.trans (hb.trans hbv.le)
  have hLp : MemLp f 2 κ := actual_spare_covector_memLp ν hc₀ hc₁ hv hK u
  have hv0 : 0<v := by linarith
  have hβ : (absoluteGain c v)^2<1 := by
    have h := physical_noise_lower hc₀ hc₁ hv
    exact sub_pos.mp ((show 0<(1:ℝ)/(2*v) by positivity).trans_le h)
  have hSM : StronglyMeasurable f := by
    unfold f spareCovector
    exact (((RetainedWarmLikelihood.ell_contDiff ν hβ).fderiv_right (m:=1) (by norm_num)).continuous.clm_apply
      continuous_const).div_const _ |>.stronglyMeasurable
  have hStep : (∫⁻ p in Icc a b, ∫⁻ y,
      ENNReal.ofReal (hsSq (normalizedSpareDerivative ν c p u y)) ∂(physicalMomentumLaw ν c p)) ≤
        ∫⁻ p in Icc a b, g (ouPrecisionClock c v p) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ:=volume)] with p hp
    let t := ouPrecisionClock c v p
    have ht : 0<t := clock_image_positive hc₀ hc₁ ha hb hbv ⟨p,hp,rfl⟩
    have hp₀ : 10≤p := ha.trans hp.1
    have hpv := hp.2.trans_lt hbv
    have hExact : (fun y => spareCovector ν c p y u) = ouMark κ f t :=
      funext (fun y => actual_physical_spare_relative_projection ν hc₀ hc₁ hp₀ hpv y u)
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (2*hsSq (fderiv ℝ (fun z => spareCovector ν c p z u) y))
            ∂(physicalMomentumLaw ν c p) :=
        lintegral_mono (fun y => ENNReal.ofReal_le_ofReal
          (hsSq_normalizedSpareDerivative_le ν hc₀ hc₁ hp₀ u y))
      _ = g t := by
        rw [hExact,physical_lower_law_matches_observedPair ν hc₀ hc₁ hp₀ hpv.le ht.le]
        unfold g
        apply lintegral_map _ (by unfold observedPair; fun_prop)
        apply Measurable.ennreal_ofReal (measurable_const.mul _)
        have hhs : Continuous (hsSq (E:=X) (F:=ℝ)) := by
          unfold hsSq
          exact continuous_finsetSum _ fun i _ =>
            ((ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ X i)).continuous.norm.pow 2)
        exact hhs.measurable.comp (measurable_fderiv ℝ _)
  refine hStep.trans ((clock_lintegral_transfer hc₀ hc₁ ha hb hbv g).trans ?_)
  exact mul_le_mul_right (ou_gradient_budget hSM hLp) _

/-- Under the literal fixed retained Bayes law, the normalized scalar
spare derivative is exactly the tested entry of full-array Qβ, evaluated
at the actual full read. -/
theorem actual_spare_normalized_derivative_full_Q
    (μ : Measure X) [IsProbabilityMeasure μ] {b p : ℝ} (hb : b^2≤1/128)
    (hp : 10≤p) (A S u w : X) :
    let ν := fixedRetainedPrior (retainedPrior μ b A) (b^2) (b • A)
    let r := √(spareVariance (b^2) p)
    let β := precisionGain p
    normalizedSpareDerivative ν (b^2) p u S w =
      fderiv ℝ (fun y => fderiv ℝ (RetainedWarmLikelihood.ell μ β) y u)
        (spareRead b r β A S) w / β^2 := by
  intro ν r β
  have hp0 : 0<p := by linarith
  have hb1 : b^2<1 := by linarith
  have hβ0 : 0<β := Real.sqrt_pos.mpr (by positivity)
  have hβ2 : β^2=p/(1+p) := Real.sq_sqrt (by positivity)
  have hβ1 : β^2<1 := by
    rw [hβ2]
    exact (div_lt_one₀ (by positivity)).mpr (by linarith)
  have hr0 : 0<spareVariance (b^2) p :=
    (show (0:ℝ)<9/10 by norm_num).trans_le (spare_variance_bounds (sq_nonneg b) hb hp).1
  have hr : 0<r := Real.sqrt_pos.mpr hr0
  have hbr : β^2=b^2+r^2 := by
    rw [hβ2,show r^2=spareVariance (b^2) p from Real.sq_sqrt hr0.le]
    unfold spareVariance
    ring
  have hη := (actual_spare_gain_Dz_eq hb1 hr hβ0 hβ1 hbr μ A S u w).2
  have hE : (fun z => spareCovector ν (b^2) p z u) =
      (fun z => fderiv ℝ (RetainedWarmLikelihood.ell ν (r/√(1-b^2))) z u / r) := rfl
  unfold normalizedSpareDerivative
  change r⁻¹*fderiv ℝ (fun z => spareCovector ν (b^2) p z u) S w = _
  rw [hE,hη,←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]

end
end ColdStartV13.VisitActualSpareInterval

open ColdStartV13.VisitActualSpareInterval
