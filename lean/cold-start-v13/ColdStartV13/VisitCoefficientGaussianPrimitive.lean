import ColdStartV13.VisitGaussianSliceEnvelope
import ColdStartV13.VisitGaussianZeroMismatch
import ColdStartV13.VisitFreshActualSkew
import ColdStartV13.VisitRMS

namespace ColdStartV13.VisitCoefficientGaussianPrimitive
open Set Filter MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitGaussianSliceEnvelope ColdStartV13.VisitGaussianInitialMismatch
noncomputable section
variable {Ω E:Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem jensen (ν:Measure ℝ) [IsProbabilityMeasure ν] (f:ℝ→E) (hf:MemLp f 2 ν):
    ‖∫t,f t ∂ν‖^2≤∫t,‖f t‖^2 ∂ν := by
  have hl:(∫t,‖f t‖ ∂ν)≤sqrt (∫t,‖f t‖^2 ∂ν) := by
    have hh:MemLp (fun t=>‖f t‖) 2 ν:=hf.norm
    have hc:MemLp (fun _:ℝ=>(1:ℝ)) 2 ν:=memLp_const _
    simpa only [Real.inner_apply,one_mul,mul_one,norm_one,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one,norm_norm] using VisitFreshActualSkew.work_le ν hc hh
  exact ((pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans hl) 2).trans_eq (sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))))

-- A compact-clamped time section makes joint measurability automatic, including at both ends.
def clip (t:ℝ) : Icc (0:ℝ) 1:=projIcc 0 1 zero_le_one t

theorem actual (μ:Measure Ω) [SFinite μ] (P V:ℝ→Ω→E) (A:ℝ) (hA:0≤A)
    (hP0:∀z,P 0 z=0) (hd:∀t∈Icc (0:ℝ) 1,∀z,HasDerivAt (fun s=>P s z) (V t z) t)
    (hc:∀z,ContinuousOn (fun t=>V t z) (Icc (0:ℝ) 1)) (hm:∀t∈Icc (0:ℝ) 1,Measurable (V t))
    (hP:∀u∈Icc (0:ℝ) 1,Measurable (P u)) (hV:∀u∈Icc (0:ℝ) 1,MemLp (V u) 2 μ ∧ rms μ (V u)≤A)
    (u:ℝ) (hu:u∈Icc (0:ℝ) 1) : MemLp (P u) 2 μ ∧ rms μ (P u)≤u*A := by
  let U:=fun t:ℝ=>u*((clip t:ℝ))
  have hU:Continuous U:=continuous_const.mul (continuous_subtype_val.comp (continuous_projIcc (h:=show (0:ℝ)≤1 by norm_num)))
  have mU(t:ℝ):U t∈Icc (0:ℝ) 1:=⟨mul_nonneg hu.1 (clip t).property.1,
    (mul_le_of_le_one_right hu.1 (clip t).property.2).trans hu.2⟩
  let g:=fun (y:ℝ×Ω)=>V (U y.1) y.2
  have hcg z:Continuous (fun t=>g (t,z)) := (hc z).comp_continuous hU mU
  have mj:Measurable g:=measurable_uncurry_of_continuous_of_measurable hcg (fun t=>hm _ (mU t))
  have pr:=VisitRMS.rms_prod_le_of_all_slices unitLaw μ g mj hA (fun t=>(hV _ (mU t)).1) (fun t=>(hV _ (mU t)).2)
  have mi:Integrable (fun y:ℝ×Ω=>‖g y‖^2) (unitLaw.prod μ):=pr.1.integrable_norm_pow (p:=2) (by norm_num)
  have hslice z:MemLp (fun t=>g (t,z)) 2 unitLaw:=by
    apply (memLp_two_iff_integrable_sq_norm (hcg z).aestronglyMeasurable).2
    exact ((hcg z).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have cp(t:ℝ)(ht:t∈Icc (0:ℝ) 1):U t=u*t:=by simp [U,clip,projIcc_of_mem zero_le_one ht]
  have hf z : P u z=u • ∫ t,g (t,z) ∂unitLaw := by
    have hh:∀t∈Icc (0:ℝ) 1,HasDerivAt (fun t=>P (u*t) z) (u • g (t,z)) t:=by
      intro t ht
      have hh:=((hd _ (mU t) z))
      rw [cp t ht] at hh
      change HasDerivAt ((fun v=>P v z) ∘ fun s=>u*s) (u • g (t,z)) t
      simpa only [g,cp t ht,mul_one] using hh.scomp t ((hasDerivAt_id t).const_mul u)
    have HI:IntervalIntegrable (fun t=>u • g (t,z)) volume 0 1:=(continuous_const.smul (hcg z)).intervalIntegrable _ _
    have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>hh t (by simpa using ht)) HI
    rw [intervalIntegral.integral_of_le zero_le_one,integral_smul,mul_one,mul_zero,hP0 z,sub_zero] at H
    exact H.symm
  have point(z:Ω):‖P u z‖^2≤u^2*(∫t,‖g (t,z)‖^2 ∂unitLaw):=by
    rw [hf z,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1,mul_pow]
    exact mul_le_mul_of_nonneg_left (jensen unitLaw _ (hslice z)) (sq_nonneg _)
  have mi':Integrable (fun z:Ω=>∫t,‖g (t,z)‖^2 ∂unitLaw) μ:=mi.swap.integral_prod_left
  have mPow:Integrable (fun z=>‖P u z‖^2) μ:=(mi'.const_mul (u^2)).mono' (((hP u hu).norm.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖P u z‖)];exact point z))
  have mp:MemLp (P u) 2 μ:=(memLp_two_iff_integrable_sq_norm (hP u hu).aestronglyMeasurable).2 mPow
  have ih:(∫z,‖P u z‖^2 ∂μ)≤u^2*(∫y,‖g y‖^2 ∂unitLaw.prod μ):=by
    rw [MeasureTheory.integral_prod_symm _ mi,←integral_const_mul]
    exact integral_mono mPow (mi'.const_mul _) point
  have rms_sq {α:Type} [MeasurableSpace α] (ν:Measure α) (f:α→E) (hf:MemLp f 2 ν):
      (rms ν f)^2=(∫z,‖f z‖^2 ∂ν) := by
    have hz:0≤∫z,‖f z‖^2 ∂ν:=integral_nonneg (fun _=>sq_nonneg _)
    have hh:rms ν f=sqrt (∫z,‖f z‖^2 ∂ν):=by
      rw [rms,hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat,Real.rpow_two,ENNReal.toReal_ofReal (Real.rpow_nonneg hz _),Real.sqrt_eq_rpow,one_div]
    rw [hh,sq_sqrt hz]
  refine ⟨mp,(sq_le_sq₀ (show 0≤rms μ (P u) from ENNReal.toReal_nonneg) (mul_nonneg hu.1 hA)).1 ?_⟩
  rw [rms_sq μ _ mp,mul_pow]
  exact ih.trans (mul_le_mul_of_nonneg_left ((rms_sq _ _ pr.1).symm.le.trans (pow_le_pow_left₀ (show 0≤rms (unitLaw.prod μ) g from ENNReal.toReal_nonneg) (show rms (unitLaw.prod μ) g≤A from pr.2) 2)) (sq_nonneg _))
end
end ColdStartV13.VisitCoefficientGaussianPrimitive
#print axioms ColdStartV13.VisitCoefficientGaussianPrimitive.actual

