import ColdStartV13.VisitFullArrayMomentumScore
import ColdStartV13.VisitActualSpareFibreEntropy
import ColdStartV13.VisitSpareEndpointScore

/-! Full vector \(z_p\) is projected on the actual fixed-retained-array
spare observation. The proof uses each canonical scalar coordinate,
retains the same Bayes array kernel, and uses its canonical conditional
KL to discharge all vector integration hypotheses. -/
namespace ColdStartV13.VisitActualFullMomentumProjection

open Real MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitFullArrayMomentumScore
open ColdStartV13.VisitFullArraySpareDerivative
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumClock ColdStartV13.VisitMomentumSemigroup
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitSourceSpareFibreLaw
open ColdStartV13.VisitSourceSpareScoreProjection ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitSpareEndpointScore ColdStartV13.VisitActualSpareFibreEntropy
open ColdStartV13.OUIntegratedMark ColdStartV13.OUJointMark ColdStartV13.OUGradientBudget
open ColdStartV13.HeatMarkCoupling ColdStartV13.GaussianConvolution
open ColdStartV13.RetainedWarmLikelihood
open scoped ENNReal ContDiff MeasureTheory ProbabilityTheory
noncomputable section

variable {I Y : Type*} [Fintype I]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => stdGaussian X

private def coordDir (i : I) : X := by
  classical
  exact EuclideanSpace.single i 1

private theorem coordInner (x : X) (i : I) : inner ℝ x (coordDir i) = x i := by
  classical
  simp [coordDir,EuclideanSpace.inner_single_right]

private theorem fullMark_coord (μ : Measure X) (β : ℝ) (V₀ : X) (i : I) :
    fullMark μ β V₀ i = fderiv ℝ (ell μ β) V₀ (coordDir i)/β := by
  calc
    _ = inner ℝ (fullMark μ β V₀) (coordDir i) := by
      exact (coordInner _ _).symm
    _ = _ := by rw [fullMark,real_inner_smul_left,toDual_symm_apply,div_eq_inv_mul]

private theorem integrable_in_ou_posterior (P : Measure X) [IsProbabilityMeasure P]
    {f : X→X} (hf : Integrable f P) (t : ℝ) (y : X) :
    Integrable f (posterior P √(clock t) (exp t • y)) := by
  let a := fun x : X => -‖x-exp t • y‖^2/(2*(√(clock t))^2)
  have ha : Continuous (fun x => exp (a x)) := by unfold a; fun_prop
  have h1 (x : X) : exp (a x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hI : Integrable (fun x => exp (a x)) P :=
    (integrable_const (1:ℝ)).mono' ha.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (exp_nonneg _)]; exact h1 x)
  change Integrable f (P.tilted a)
  refine (integrable_tilted_iff hI _).2 ?_
  apply hf.norm.mono' (ha.aestronglyMeasurable.smul hf.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    change ‖exp (a x) • f x‖ ≤ ‖f x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 x)

-- The same retained sufficient row A and canonical X-history posterior
-- are used at both precisions. Only the physical spare row changes.
def fullReadoutMark (μ : Measure X) (b p : ℝ) (A S : X) : X :=
  fullMark μ (precisionGain p) (spareRead b √(spareVariance (b^2) p) (precisionGain p) A S)

omit [FiniteDimensional ℝ Y] in
theorem source_fullReadoutMark_coord (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) {b p : ℝ} (hb : b^2≤1/128) (hp : 10≤p)
    (A : Y) (S : X) (i : I) :
    fullReadoutMark μ b p (J.adjoint A) S i =
      spareCovector (standardizedBayes μ J b A) (b^2) p S (coordDir i) := by
  let β := precisionGain p
  let r := √(spareVariance (b^2) p)
  have hp₀ : 0<p := by linarith
  have hb₁ : b^2<1 := by linarith
  have hβ₀ : 0<β := by dsimp [β,precisionGain]; positivity
  have hβ₂ : β^2=p/(1+p) := Real.sq_sqrt (by positivity)
  have hβ : β^2<1 := by rw [hβ₂,div_lt_one (by positivity)]; linarith
  have hr₀ : 0<spareVariance (b^2) p :=
    (show 0<(9:ℝ)/10 by norm_num).trans_le (spare_variance_bounds (sq_nonneg b) hb hp).1
  have hr : 0<r := sqrt_pos.mpr hr₀
  have hC : β^2=b^2+r^2 := by rw [hβ₂,show r^2=spareVariance (b^2) p from sq_sqrt hr₀.le]; unfold spareVariance; ring
  let K := posteriorReadKernel μ J b
  let : IsMarkovKernel K := posteriorReadKernel_markov μ J hb₁
  have hprior : standardizedBayes μ J b A =
      fixedRetainedPrior (retainedPrior μ b (J.adjoint A)) (b^2) (b • J.adjoint A) := by
    change sourceSparePrior K (fun _ => b^2) (fun y => b • J.adjoint y) A = _
    rw [sourceSparePrior_apply K measurable_const (by fun_prop),show K A=retainedPrior μ b (J.adjoint A) from
      posteriorReadKernel_apply μ J b A]
  have h := (actual_spare_gain_Dz_eq hb₁ hr hβ₀ hβ hC μ (J.adjoint A) S
    (coordDir i) 0).1
  rw [fullReadoutMark,fullMark_coord,spareCovector,hprior]
  exact h.symm

omit [FiniteDimensional ℝ Y] in
private theorem full_readout_eq_riesz (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) {b p : ℝ} (hb : b^2≤1/128) (hp : 10≤p) (A : Y) (S : X) :
    fullReadoutMark μ b p (J.adjoint A) S =
      (toDual ℝ X).symm (spareRelativeScoreCLM (standardizedBayes μ J b A) (b^2) p S) := by
  ext i
  have hq : (toDual ℝ X).symm (spareRelativeScoreCLM
      (standardizedBayes μ J b A) (b^2) p S) i =
      spareCovector (standardizedBayes μ J b A) (b^2) p S (coordDir i) := by
    rw [←spare_CLM_apply,←toDual_symm_apply]
    exact (coordInner _ _).symm
  exact (source_fullReadoutMark_coord μ J hb hp A S i).trans hq.symm

omit [FiniteDimensional ℝ Y] in
set_option maxHeartbeats 900000 in
/-- At every actual retained row with finite conditional KL, the lower
full-source vector mark is the canonical lower-observation conditional
expectation of the higher mark. -/
theorem actual_spare_read_vector_projection (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) {b p v : ℝ} (hb : b^2≤1/128) (hp : 10≤p) (hpv : p<v) (A : Y)
    (hK : klDiv (standardizedBayes μ J b A) γ≠⊤) :
    let κ := sourceSpareKernel (posteriorReadKernel μ J b) (fun _ => b^2)
      (fun y => b • J.adjoint y) v
    let ν := κ A
    let t := ouPrecisionClock (b^2) v p
    let Z := coupledLaw ν
    Z[(fun w => fullReadoutMark μ b v (J.adjoint A) (priorPoint w)) |
      (inferInstance : MeasurableSpace X).comap (ouObserved t)] =ᵐ[Z]
      fun w => fullReadoutMark μ b p (J.adjoint A) (ouObserved t w) := by
  intro κ ν t Z
  let K := posteriorReadKernel μ J b
  let c := fun _ : Y => b^2
  let m := fun y : Y => b • J.adjoint y
  have hc : Measurable c := measurable_const
  have hm : Measurable m := by unfold m; fun_prop
  have hb₁ : b^2<1 := by linarith
  let : IsMarkovKernel K := posteriorReadKernel_markov μ J hb₁
  let : IsMarkovKernel κ := sourceSpareKernel_markov K hc hm v
  let : IsProbabilityMeasure ν := inferInstance
  let V₀ := standardizedBayes μ J b
  let : IsMarkovKernel V₀ := standardizedBayes_markov μ J hb₁
  have hv : 10≤v := hp.trans hpv.le
  have hlaw : ν = physicalMomentumLaw (V₀ A) (b^2) v :=
    sourceSpareKernel_apply K hc hm v A hb₁
  have ht : 0<t := clock_image_positive (sq_nonneg b) hb hp le_rfl hpv ⟨p,⟨le_rfl,le_rfl⟩,rfl⟩
  let f := fullReadoutMark μ b v (J.adjoint A)
  have hLp : MemLp f 2 ν := by
    rw [hlaw]
    let D := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hF : f = D ∘ spareRelativeScoreCLM (V₀ A) (b^2) v :=
      funext (full_readout_eq_riesz μ J hb hv A)
    rw [hF]
    exact D.comp_memLp' (spare_CLM_energy (V₀ A) (sq_nonneg b) hb hv hK).1
  have hI := hLp.integrable (by norm_num)
  have hf : StronglyMeasurable f := by
    have hv₀ : 0<v := by linarith
    have hβ : (precisionGain v)^2<1 := by
      unfold precisionGain
      rw [Real.sq_sqrt (by positivity : 0≤v/(1+v)),div_lt_one (by linarith)]
      linarith
    have hComp : Continuous (spareRead b √(spareVariance (b^2) v)
      (precisionGain v) (J.adjoint A)) := by unfold spareRead; fun_prop
    have hFM : Continuous (fullMark (I:=I) μ (precisionGain v)) :=
      ((toDual ℝ X).symm.continuous.comp ((ell_contDiff μ hβ).continuous_fderiv
        (by norm_num))).const_smul ((precisionGain v)⁻¹)
    exact (hFM.comp hComp).stronglyMeasurable
  have hCE := ouMark_eq_condExp hf hI ht
  refine hCE.trans (Filter.Eventually.of_forall fun w => ?_)
  let y := ouObserved t w
  change ouMark ν f t y = fullReadoutMark μ b p (J.adjoint A) y
  let Q := posterior ν √(clock t) (exp t • y)
  have hQI : Integrable f Q := integrable_in_ou_posterior ν hI t y
  ext i
  let Li : X→L[ℝ]ℝ := EuclideanSpace.proj i
  change Li (∫ S, f S ∂Q) = fullReadoutMark μ b p (J.adjoint A) y i
  rw [←Li.integral_comp_comm hQI,source_fullReadoutMark_coord μ J hb hp A y i]
  have hCi (S : X) : Li (f S) = spareCovector (V₀ A) (b^2) v S (coordDir i) :=
    source_fullReadoutMark_coord μ J hb hv A S i
  simp_rw [hCi]
  exact (actual_spare_kernel_relative_projection K hc hm hp hpv A (sq_nonneg b) hb y
    (coordDir i)).symm

omit [FiniteDimensional ℝ Y] in
theorem actual_source_lower_spare_law (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) {b p v : ℝ} (hb : b^2≤1/128) (hp : 10≤p) (hpv : p<v) (A : Y) :
    let κ (q : ℝ) := sourceSpareKernel (posteriorReadKernel μ J b) (fun _ => b^2)
      (fun y => b • J.adjoint y) q
    let t := ouPrecisionClock (b^2) v p
    (coupledLaw (κ v A)).map (ouObserved t) = κ p A := by
  intro κ t
  let K := posteriorReadKernel μ J b
  let c := fun _ : Y => b^2
  let m := fun y : Y => b • J.adjoint y
  let V₀ := standardizedBayes μ J b
  have hc : Measurable c := measurable_const
  have hm : Measurable m := by unfold m; fun_prop
  have hb₁ : b^2<1 := by linarith
  let : IsMarkovKernel K := posteriorReadKernel_markov μ J hb₁
  let : IsMarkovKernel V₀ := standardizedBayes_markov μ J hb₁
  have ht : 0<t := clock_image_positive (sq_nonneg b) hb hp le_rfl hpv ⟨p,⟨le_rfl,le_rfl⟩,rfl⟩
  have hK (q : ℝ) : κ q A = physicalMomentumLaw (V₀ A) (b^2) q :=
    sourceSpareKernel_apply K hc hm q A hb₁
  have hMap := physical_lower_law_matches_observedPair (V₀ A) (sq_nonneg b) hb hp hpv.le ht.le
  have hM : Measurable (observedPair (E:=X) t) := by unfold observedPair; fun_prop
  have he : ouObserved (E:=X) t = observedPair t ∘ Prod.fst := rfl
  rw [hK p,hMap,he,coupledLaw,←Measure.map_map hM measurable_fst,Measure.map_fst_prod,
    measure_univ,one_smul,hK v]

/-- The actual high-precision spare kernel of the comparison array is
used on almost every retained row of the physical Bayes experiment. -/
theorem actual_array_vector_momentum_projected (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {b p v : ℝ} (hb : b^2≤1/128) (hp : 10≤p) (hpv : p<v) (hK : klDiv μ γ≠⊤) :
    let κ (q : ℝ) := sourceSpareKernel (posteriorReadKernel μ J b) (fun _ => b^2)
      (fun y => b • J.adjoint y) q
    let t := ouPrecisionClock (b^2) v p
    ∀ᵐ A ∂(sourceRetainedJoint μ J b).fst,
      let Z := coupledLaw (κ v A)
      Z.map (ouObserved t) = κ p A ∧
      Z[(fun w => fullReadoutMark μ b v (J.adjoint A) (priorPoint w)) |
        (inferInstance : MeasurableSpace X).comap (ouObserved t)] =ᵐ[Z]
        fun w => fullReadoutMark μ b p (J.adjoint A) (ouObserved t w) := by
  intro κ t
  have hA := (actual_retained_conditional_entropy μ J hJ (show b^2<1 by linarith)).2 hK
  exact hA.mono (fun A h => ⟨actual_source_lower_spare_law μ J hb hp hpv A,
    actual_spare_read_vector_projection μ J hb hp hpv A h⟩)

end
end ColdStartV13.VisitActualFullMomentumProjection
open ColdStartV13.VisitActualFullMomentumProjection

