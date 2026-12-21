import ColdStartV13.VisitActualSpareInterval
import ColdStartV13.VisitActualSpareFibreEntropy
import ColdStartV13.VisitRetainedOUTimeBudget
import ColdStartV13.VisitSourceSpareScoreProjection
/-! Retained history average of the actual physical interval. Each direction
can be a retained-measurable column of the positive curvature square root. -/
namespace ColdStartV13.VisitActualSpareHistoryInterval
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitActualSpareFibreEntropy
open ColdStartV13.VisitActualSpareInterval ColdStartV13.VisitFullArraySpareDerivative
open ColdStartV13.VisitSourceSpareScoreProjection ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumSemigroup
open ColdStartV13.VisitParametricRetainedMap ColdStartV13.GaussianHilbertSchmidt
open scoped ENNReal Topology ProbabilityTheory
noncomputable section
variable {I A : Type*} [Fintype I] [MeasurableSpace A]
local notation "X" => V I
local notation "γ" => (stdGaussian X)

private def clippedPhysicalKernel (K : Kernel A X) (c : ℝ) : Kernel (ℝ×A) X :=
  retainingMap ((K.comap Prod.snd measurable_snd).prod (Kernel.const _ γ))
    (fun q => absoluteGain c (max 10 q.1.1) • q.2.1 +
      √(1-(absoluteGain c (max 10 q.1.1))^2) • q.2.2)

private theorem clippedPhysicalKernel_apply (K : Kernel A X) [IsMarkovKernel K] (c : ℝ) (q : ℝ×A) :
    clippedPhysicalKernel K c q = physicalMomentumLaw (K q.2) c (max 10 q.1) := by
  unfold clippedPhysicalKernel
  rw [retainingMap_apply _ (by unfold absoluteGain spareVariance; fun_prop),Kernel.prod_apply,
    Kernel.comap_apply,Kernel.const_apply,physical_law_is_absolute_observation]
  rfl

private theorem clippedPhysicalKernel_markov (K : Kernel A X) [IsMarkovKernel K] (c : ℝ) :
    IsMarkovKernel (clippedPhysicalKernel K c) := by
  unfold clippedPhysicalKernel
  exact retainingMap_markov _ (by unfold absoluteGain spareVariance; fun_prop)

def directionalMarkPrice (K : Kernel A X) (c : ℝ) (u : A→X) (p : ℝ) (A₀ : A) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (‖spareCovector (K A₀) c (max 10 p) y (u A₀)‖^2)
    ∂(physicalMomentumLaw (K A₀) c (max 10 p))

def directionalCurvaturePrice (K : Kernel A X) (c : ℝ) (u : A→X) (p : ℝ) (A₀ : A) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (hsSq (normalizedSpareDerivative (K A₀) c (max 10 p) (u A₀) y))
    ∂(physicalMomentumLaw (K A₀) c (max 10 p))

private theorem clippedScore_measurable (K : Kernel A X) [IsMarkovKernel K]
    {c : ℝ} (hc0 : 0≤c) (hc1 : c≤1/128) {u : A→X} (hu : Measurable u) :
    Measurable (fun z : (ℝ×A)×X => spareCovector (K z.1.2) c (max 10 z.1.1) z.2 (u z.1.2)) := by
  let L : Kernel (ℝ×A) X := K.comap Prod.snd measurable_snd
  simpa only [L,Kernel.comap_apply,Function.comp_apply] using
    spareCovector_measurable L (c:=fun _ => c) (p:=fun q => max 10 q.1) measurable_const
      (measurable_const.max measurable_fst) (fun _ => hc0) (fun _ => hc1)
      (fun _ => le_max_left _ _) (hu.comp measurable_snd)

theorem directionalMarkPrice_measurable (K : Kernel A X) [IsMarkovKernel K]
    {c : ℝ} (hc0 : 0≤c) (hc1 : c≤1/128) {u : A→X} (hu : Measurable u) :
    Measurable (Function.uncurry (directionalMarkPrice K c u)) := by
  let L := clippedPhysicalKernel K c
  let : IsMarkovKernel L := clippedPhysicalKernel_markov K c
  have hM := ((clippedScore_measurable K hc0 hc1 hu).norm.pow_const 2).ennreal_ofReal
  have h := hM.lintegral_kernel_prod_right' (κ:=L)
  change Measurable (fun q : ℝ×A => ∫⁻ y, ENNReal.ofReal
    (‖spareCovector (K q.2) c (max 10 q.1) y (u q.2)‖^2) ∂(physicalMomentumLaw (K q.2) c (max 10 q.1)))
  simpa only [L,clippedPhysicalKernel_apply] using h

set_option maxHeartbeats 350000 in
theorem directionalCurvaturePrice_measurable (K : Kernel A X) [IsMarkovKernel K]
    {c : ℝ} (hc0 : 0≤c) (hc1 : c≤1/128) {u : A→X} (hu : Measurable u) :
    Measurable (Function.uncurry (directionalCurvaturePrice K c u)) := by
  let D := fun (w : X) (z : (ℝ×A)×X) =>
    fderiv ℝ (fun y => spareCovector (K z.1.2) c (max 10 z.1.1) y (u z.1.2)) z.2 w
  let φ := fun z : (ℝ×A)×X => spareCovector (K z.1.2) c (max 10 z.1.1) z.2 (u z.1.2)
  have hφ : Measurable φ := clippedScore_measurable K hc0 hc1 hu
  have hD (w : X) : Measurable (D w) := by
    let F := fun t : ℝ => fun z : (ℝ×A)×X =>
      slope (fun h : ℝ => φ (z.1,z.2+h • w)) 0 t
    apply measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℝ)) (f:=F)
    · intro t
      have hM (a : ℝ) : Measurable (fun z : (ℝ×A)×X => φ (z.1,z.2+a • w)) :=
        hφ.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
      simp only [F,slope_def_module]
      exact ((hM t).sub (hM 0)).const_smul ((t-0)⁻¹ : ℝ)
    · apply tendsto_pi_nhds.mpr
      intro z
      let p := max 10 z.1.1
      let ν := K z.1.2
      have hp : 10≤p := le_max_left _ _
      have hp0 : 0<p := by linarith
      have hβ : (absoluteGain c p)^2<1 :=
        sub_pos.mp ((show 0<(1:ℝ)/(2*p) by positivity).trans_le (physical_noise_lower hc0 hc1 hp))
      have hS : DifferentiableAt ℝ (fun y => spareCovector ν c p y (u z.1.2)) z.2 := by
        unfold spareCovector
        exact ((((RetainedWarmLikelihood.ell_contDiff ν hβ).fderiv_right (m:=1) (by norm_num)).clm_apply
          contDiff_const).div_const _).differentiable (by norm_num) z.2
      have hd : HasDerivAt (fun t : ℝ => z.2+t • w) w 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z.2
      have hS' : HasFDerivAt (fun y => spareCovector ν c p y (u z.1.2)) (fderiv ℝ (fun y => spareCovector ν c p y (u z.1.2)) z.2)
          (z.2+(0:ℝ) • w) := by simpa using hS.hasFDerivAt
      have hE := hS'.comp_hasDerivAt 0 hd
      change Tendsto (fun t => slope (fun h : ℝ => φ (z.1,z.2+h • w)) 0 t)
        (𝓝[≠] (0:ℝ)) (𝓝 (D w z))
      simpa only [φ,D,ν,p,Function.comp_def,zero_smul,add_zero] using hE.tendsto_slope
  have hg : Measurable (fun z : (ℝ×A)×X => ENNReal.ofReal
      (hsSq (normalizedSpareDerivative (K z.1.2) c (max 10 z.1.1) (u z.1.2) z.2))) := by
    unfold hsSq normalizedSpareDerivative
    simp only [smul_apply,smul_eq_mul]
    have hR : Measurable (fun z : (ℝ×A)×X => (√(spareVariance c (max 10 z.1.1)))⁻¹) := by
      unfold spareVariance
      fun_prop
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_sum _ (fun i _ => ((hR.mul (hD (stdOrthonormalBasis ℝ X i))).norm.pow_const 2))
  let L := clippedPhysicalKernel K c
  let : IsMarkovKernel L := clippedPhysicalKernel_markov K c
  change Measurable (fun q : ℝ×A => ∫⁻ y, ENNReal.ofReal
    (hsSq (normalizedSpareDerivative (K q.2) c (max 10 q.1) (u q.2) y))
      ∂(physicalMomentumLaw (K q.2) c (max 10 q.1)))
  simpa only [L,clippedPhysicalKernel_apply] using (hg.lintegral_kernel_prod_right' (κ:=L))

set_option maxHeartbeats 150000 in
theorem source_history_directional_interval
    (K : Kernel A X) [IsMarkovKernel K] (ρ : Measure A) [IsProbabilityMeasure ρ]
    (hK : ∀ᵐ A₀ ∂ρ, klDiv (K A₀) γ ≠ ∞)
    {c a b v : ℝ} (hc0 : 0≤c) (hc1 : c≤1/128) (ha : 10≤a) (hb : a≤b) (hbv : b<v)
    {u : A→X} (hu : Measurable u) :
    (∫⁻ p in Icc a b, ∫⁻ A₀, directionalCurvaturePrice K c u p A₀ ∂ρ) ≤
      ENNReal.ofReal (8*v^2)*(∫⁻ A₀, directionalMarkPrice K c u v A₀ ∂ρ) := by
  have hv : 10≤v := ha.trans (hb.trans hbv.le)
  have hM := directionalCurvaturePrice_measurable K hc0 hc1 hu
  have hN0 : Measurable (fun q : ℝ×A => directionalMarkPrice K c u q.1 q.2) :=
    directionalMarkPrice_measurable K hc0 hc1 hu
  have hN : Measurable (directionalMarkPrice K c u v) := by
    let f : A→ℝ×A := fun x => (v,x)
    have hf : Measurable f := measurable_const.prodMk measurable_id
    simpa only [f,Function.comp_def] using (hN0.comp hf)
  have hSwap : (∫⁻ p in Icc a b, ∫⁻ A₀, directionalCurvaturePrice K c u p A₀ ∂ρ) =
      ∫⁻ A₀, (∫⁻ p in Icc a b, directionalCurvaturePrice K c u p A₀) ∂ρ :=
    lintegral_lintegral_swap (μ:=(volume : Measure ℝ).restrict (Icc a b)) (ν:=ρ)
      (f:=directionalCurvaturePrice K c u) hM.aemeasurable
  rw [hSwap,←lintegral_const_mul _ hN]
  apply lintegral_mono_ae
  filter_upwards [hK] with A₀ hA
  let ν := K A₀
  have hLp := actual_spare_covector_memLp ν hc0 hc1 hv hA (u A₀)
  have hi : Integrable (fun y => ‖spareCovector ν c v y (u A₀)‖^2)
      (physicalMomentumLaw ν c v) :=
    (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  unfold directionalMarkPrice
  rw [max_eq_right hv,←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => sq_nonneg _))]
  have hLclamp : (∫⁻ p in Icc a b, directionalCurvaturePrice K c u p A₀) =
      ∫⁻ p in Icc a b, ∫⁻ y,
        ENNReal.ofReal (hsSq (normalizedSpareDerivative ν c p (u A₀) y)) ∂(physicalMomentumLaw ν c p) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ:=volume)] with p hp
    simp only [directionalCurvaturePrice,max_eq_right (ha.trans hp.1),ν]
  rw [hLclamp]
  exact actual_spare_precision_interval ν hc0 hc1 ha hb hbv hA (u A₀)


section Actual
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- All chosen directions are retained-measurable, so the same history
and the same actual fixed-fibre intervals support the entire finite
PSD/Parseval sum. In particular one may take B(A)*e for a measurable
square root B and an output ONB e. -/
theorem actual_retained_directions_interval (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {c a b v r : ℝ} (hc : c=r^2) (hc1 : c≤1/128) (ha : 10≤a) (hb : a≤b) (hbv : b<v)
    (hK : klDiv μ γ≠∞)
    {M : Type*} [Fintype M] (u : M→Y→X) (hu : ∀ i,Measurable (u i)) :
    let K := standardizedBayes μ J r
    let ρ := (sourceRetainedJoint μ J r).fst
    (∫⁻ p in Icc a b, ∫⁻ A₀, ∑ i, directionalCurvaturePrice K c (u i) p A₀ ∂ρ) ≤
      ENNReal.ofReal (8*v^2)*(∫⁻ A₀, ∑ i, directionalMarkPrice K c (u i) v A₀ ∂ρ) := by
  classical
  intro K ρ
  have hr : r^2<1 := by linarith
  have hc0 : 0≤c := hc ▸ sq_nonneg r
  let : IsMarkovKernel K := standardizedBayes_markov μ J hr
  let : IsProbabilityMeasure ρ := inferInstance
  have h := (actual_retained_conditional_entropy μ J hJ hr).2 hK
  have hM (i : M) := directionalCurvaturePrice_measurable K hc0 hc1 (hu i)
  have hN (i : M) := directionalMarkPrice_measurable K hc0 hc1 (hu i)
  have hMap (p : ℝ) : Measurable (fun y : Y => (p,y)) := measurable_const.prodMk measurable_id
  have hMp (p : ℝ) (i : M) : Measurable (directionalCurvaturePrice K c (u i) p) := by
    simpa only [Function.comp_def,Function.uncurry] using ((hM i).comp (hMap p))
  have hNp (p : ℝ) (i : M) : Measurable (directionalMarkPrice K c (u i) p) := by
    simpa only [Function.comp_def,Function.uncurry] using ((hN i).comp (hMap p))
  have hQp (i : M) : Measurable (fun p => ∫⁻ z, directionalCurvaturePrice K c (u i) p z ∂ρ) :=
    (hM i).lintegral_prod_right'
  let C := ENNReal.ofReal (8*v^2)
  calc
    _ = ∫⁻ p in Icc a b, ∑ i, ∫⁻ A₀, directionalCurvaturePrice K c (u i) p A₀ ∂ρ := by
      apply lintegral_congr
      intro p
      exact lintegral_finsetSum _ (fun i _ => hMp p i)
    _ = ∑ i, ∫⁻ p in Icc a b, ∫⁻ A₀, directionalCurvaturePrice K c (u i) p A₀ ∂ρ :=
      lintegral_finsetSum _ (fun i _ => hQp i)
    _ ≤ ∑ i, C*(∫⁻ A₀, directionalMarkPrice K c (u i) v A₀ ∂ρ) :=
      Finset.sum_le_sum (fun i _ => source_history_directional_interval K ρ h hc0 hc1 ha hb hbv (hu i))
    _ = _ := by
      rw [lintegral_finsetSum _ (fun i _ => hNp v i),Finset.mul_sum]

end Actual
end
end ColdStartV13.VisitActualSpareHistoryInterval

open ColdStartV13.VisitActualSpareHistoryInterval
