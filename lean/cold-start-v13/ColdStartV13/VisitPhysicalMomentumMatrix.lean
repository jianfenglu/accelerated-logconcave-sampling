import ColdStartV13.VisitGaussianFibreClock
import ColdStartV13.VisitClockMatrixTest
import ColdStartV13.VisitMomentumSemigroup
import ColdStartV13.VisitMomentumPair

/-! The actual precision-averaged momentum matrix of the Appendix B
spare observation, and its exact pairing against an upper mark. -/
namespace ColdStartV13.VisitPhysicalMomentumMatrix

open Real MeasureTheory ProbabilityTheory Set Finset Filter WithLp InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.VisitParametricGaussianHessian ColdStartV13.VisitGaussianFibreClock
open ColdStartV13.VisitClockPayoffFubini ColdStartV13.VisitClockMatrixTest
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumSemigroup ColdStartV13.VisitMomentumForm ColdStartV13.VisitMomentumPair
open ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open scoped RealInnerProductSpace
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))

def physicalStd (c p : ℝ) := √(physicalNoiseVariance c p)
def physicalMatrixObserver (c v : ℝ) (q : ℝ×(V I×V I)) : V I :=
  observedPair (ouPrecisionClock c v q.1) q.2

omit [DecidableEq I] in
theorem absoluteGain_measurable (c : ℝ) : Measurable (absoluteGain c) := by
  unfold absoluteGain spareVariance
  fun_prop

omit [DecidableEq I] in
theorem physicalStd_measurable (c : ℝ) : Measurable (physicalStd c) := by
  unfold physicalStd physicalNoiseVariance
  exact Real.continuous_sqrt.measurable.comp (measurable_const.sub ((absoluteGain_measurable c).pow_const 2))

omit [DecidableEq I] in
theorem physicalMatrixObserver_measurable (c v : ℝ) : Measurable (physicalMatrixObserver (I:=I) c v) := by
  have hT : Measurable (ouPrecisionClock c v) := by
    unfold ouPrecisionClock
    change Measurable (fun p => spareLogGain c v-log (absoluteGain c p))
    exact measurable_const.sub (Real.measurable_log.comp (absoluteGain_measurable c))
  unfold physicalMatrixObserver observedPair clock
  fun_prop

omit [DecidableEq I] in
theorem physicalStd_positive {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) :
    0 < physicalStd c p := by
  have hp' : 0 < p := by linarith
  exact Real.sqrt_pos.mpr ((show 0 < 1/(2*p) by positivity).trans_le (physical_noise_lower hc₀ hc₁ hp))

theorem fibreQ_is_actual (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) (x : V I) :
    fibreQ μ (absoluteGain c) (physicalStd c) (p,x) =
      qCoordinates (physicalMomentumPotential μ c p) x := by
  ext ij
  let b := EuclideanSpace.basisFun I ℝ
  let W := physicalMomentumPotential μ c p
  change ⟪b ij.1,b ij.2⟫ -
    parametricHessian μ (absoluteGain c) (physicalStd c) (b ij.1) (b ij.2) (p,x) =
      qEntry W ij.1 ij.2 x
  rw [parametricHessian_eq _ _ _ _ _ _ _ (physicalStd_positive hc₀ hc₁ hp),
    qEntry_hessian_coords W (physical_momentum_contDiff μ hc₀ hc₁ hp)]
  have hb (i : I) : b i = basisDir i := EuclideanSpace.basisFun_apply I ℝ i
  have hδ := orthonormal_iff_ite.mp b.orthonormal ij.1 ij.2
  rw [hδ,hb,hb]
  rfl

def physicalClockMatrixKernel (μ : Measure (V I)) (χ : ℝ → ℝ) (c v : ℝ)
    (q : ℝ×(V I×V I)) : Mat I :=
  χ q.1 • fibreQ μ (absoluteGain c) (physicalStd c) (q.1,physicalMatrixObserver c v q)

omit [DecidableEq I] in
theorem physicalClockMatrixKernel_measurable (μ : Measure (V I)) [IsFiniteMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (c v : ℝ) :
    Measurable (physicalClockMatrixKernel μ χ c v) :=
  (hχ.comp measurable_fst).smul ((fibreQ_measurable μ (absoluteGain_measurable c)
    (physicalStd_measurable c)).comp (measurable_fst.prodMk (physicalMatrixObserver_measurable c v)))

omit [DecidableEq I] in
theorem physicalClockMatrixKernel_integrable (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {c a u v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hu : a ≤ u) (huv : u < v) :
    Integrable (physicalClockMatrixKernel μ χ c v)
      ((volume.restrict (Icc a u)).prod ((physicalMomentumLaw μ c v).prod (stdGaussian (V I)))) := by
  let ν := physicalMomentumLaw μ c v
  have : IsProbabilityMeasure ν := by
    unfold ν physicalMomentumLaw
    have : IsProbabilityMeasure (scaledPrior μ c v) := (Measure.isProbabilityMeasure_map_iff
      (show AEMeasurable (fun x : V I => absoluteGain c v • x) μ from by fun_prop)).mpr inferInstance
    exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  refine fibreQ_clock_integrable μ ν (volume.restrict (Icc a u)) (absoluteGain_measurable c)
    (physicalStd_measurable c) (physicalMatrixObserver c v) (physicalMatrixObserver_measurable c v)
    (C:=2*v) ?_ χ hχ hB
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
  have hP : 10 ≤ p := ha.trans hp.1
  have hvP : p ≤ v := hp.2.trans huv.le
  have hStd := physicalStd_positive hc₀ hc₁ hP
  have hU : (physicalStd c p)^2 = physicalNoiseVariance c p := by
    unfold physicalStd
    have hp0 : 0 < p := by linarith
    exact Real.sq_sqrt ((show 0 ≤ 1/(2*p) by positivity).trans (physical_noise_lower hc₀ hc₁ hP))
  have hT := clock_image_positive hc₀ hc₁ ha hu huv ⟨p,hp,rfl⟩
  refine ⟨hStd,?_,?_⟩
  · rw [hU]
    have hPos : 0 < p := by linarith
    have hI := inv_le_inv₀ (hU ▸ sq_pos_of_pos hStd) (by positivity : 0 < (2*p)⁻¹)
    have hNoise := physical_noise_lower hc₀ hc₁ hP
    rw [one_div] at hNoise
    exact (by
      simpa only [inv_inv] using hI.mpr hNoise :
      (physicalNoiseVariance c p)⁻¹ ≤ 2*p).trans (by linarith)
  · rw [hU]
    exact (physical_lower_law_matches_observedPair μ hc₀ hc₁ hP hvP hT.le).symm

def physicalClockT (μ : Measure (V I)) (χ : ℝ → ℝ) (c a u v : ℝ) (x : V I) : Mat I :=
  upperAverage (volume.restrict (Icc a u)) (stdGaussian (V I)) (physicalClockMatrixKernel μ χ c v) x

omit [DecidableEq I] in
theorem physicalClockT_measurable (μ : Measure (V I)) [IsFiniteMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (c a u v : ℝ) :
    Measurable (physicalClockT μ χ c a u v) :=
  upperAverage_measurable _ _ _ (physicalClockMatrixKernel_measurable μ hχ c v)

def physicalMomentumPayoff (μ : Measure (V I)) (f : V I → Mat I) (c v p : ℝ) : ℝ :=
  ∫ z : V I×V I,
    momentumPair (physicalMomentumPotential μ c p) (physicalMatrixObserver c v (p,z)) (f z.1)
    ∂((physicalMomentumLaw μ c v).prod (stdGaussian (V I)))

theorem physicalClockT_pairing (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {c a u v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hu : a ≤ u) (huv : u < v)
    {f : V I → Mat I} (hf : StronglyMeasurable f) {C : ℝ} (hF : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, markFunctional (f x) (physicalClockT μ χ c a u v x) ∂physicalMomentumLaw μ c v) =
      ∫ p in Icc a u, χ p*physicalMomentumPayoff μ f c v p := by
  let ν := physicalMomentumLaw μ c v
  have : IsProbabilityMeasure ν := by
    unfold ν physicalMomentumLaw
    have : IsProbabilityMeasure (scaledPrior μ c v) := (Measure.isProbabilityMeasure_map_iff
      (show AEMeasurable (fun x : V I => absoluteGain c v • x) μ from by fun_prop)).mpr inferInstance
    exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hI := physicalClockMatrixKernel_integrable μ hχ hB hc₀ hc₁ ha hu huv
  let B := fun x => markFunctional (f x)
  have hb : StronglyMeasurable B := markFunctional_continuous.comp_stronglyMeasurable hf
  have hc (x : V I) : ‖B x‖ ≤ (Fintype.card I:ℝ)^2*C :=
    (markFunctional_norm (f x)).trans (mul_le_mul_of_nonneg_left (hF x) (sq_nonneg _))
  change (∫ x, B x (upperAverage (volume.restrict (Icc a u)) (stdGaussian (V I))
    (physicalClockMatrixKernel μ χ c v) x) ∂ν) = _
  rw [(upperAverage_payoff _ ν _ _ hI B hb hc).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
  unfold physicalMomentumPayoff
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change markFunctional (f z.1) (χ p • fibreQ μ (absoluteGain c) (physicalStd c)
      (p,physicalMatrixObserver c v (p,z))) = _
    rw [map_smul,smul_eq_mul,fibreQ_is_actual μ hc₀ hc₁ (ha.trans hp.1),markFunctional_apply]
    rfl

end
end ColdStartV13.VisitPhysicalMomentumMatrix
