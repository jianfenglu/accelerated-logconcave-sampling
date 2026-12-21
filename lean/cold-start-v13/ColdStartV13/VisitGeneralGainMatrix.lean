import ColdStartV13.VisitGeneralGainFacts
import ColdStartV13.VisitPhysicalMomentumLower
namespace ColdStartV13.VisitGeneralGainMatrix
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitGeneralGainObservation
open ColdStartV13.VisitGainFamilyPotential ColdStartV13.VisitGainFamilyObservation
open ColdStartV13.VisitPhysicalMomentumLower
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


structure Chart (g dg : ℝ→ℝ) (a v m η : ℝ)  : Prop extends Window g dg a v m where
  measurable : Measurable g
  positiveNoise : 0<η
  noise : ∀r∈Icc a v, η/r≤1-(g r)^2

variable {g dg : ℝ→ℝ} {a v m η : ℝ}
theorem Chart.bounds (C : Chart g dg a v m η) {p : ℝ} (hp : p∈Icc a v) :
    0<1-(g p)^2 ∧ (1-(g p)^2)⁻¹≤p/η ∧ p/η≤v/η := by
  have h := C.noise p hp
  have hη := C.positiveNoise
  have h' := div_pos hη (C.start.trans_le hp.1)
  have hn := h'.trans_le h
  refine ⟨hn,?_,div_le_div_of_nonneg_right hp.2 hη.le⟩
  rw [←inv_div]; exact (inv_le_inv₀ hn h').2 h

def noiseStd (g : ℝ→ℝ) (p : ℝ) := √(1-(g p)^2)
def observer (g : ℝ→ℝ) (v : ℝ) (q : ℝ×(V I×V I)) := observedPair (time g v q.1) q.2
theorem noiseStd_measurable (hg : Measurable g) : Measurable (noiseStd g) := by
  unfold noiseStd; fun_prop
omit [DecidableEq I] in
theorem observer_measurable (hg : Measurable g) : Measurable (observer (I:=I) g v) := by
  have hT : Measurable (time g v) := measurable_const.sub (Real.measurable_log.comp hg)
  unfold observer observedPair clock
  fun_prop
omit [DecidableEq I] in
theorem probability (μ : Measure (V I)) [IsProbabilityMeasure μ] (r : ℝ) : IsProbabilityMeasure (gainLaw μ r) := by
  unfold gainLaw
  apply (Measure.isProbabilityMeasure_map_iff _).2 inferInstance
  fun_prop
theorem matrix_eq (μ : Measure (V I)) [IsProbabilityMeasure μ] {p : ℝ} (hn : 0<1-(g p)^2) (x : V I) :
    fibreQ μ g (noiseStd g) (p,x)=qCoordinates (gainPotential μ (g p)) x := by
  ext ij
  let b := EuclideanSpace.basisFun I ℝ
  let W := gainPotential μ (g p)
  change ⟪b ij.1,b ij.2⟫ - parametricHessian μ g (noiseStd g) (b ij.1) (b ij.2) (p,x)=qEntry W ij.1 ij.2 x
  rw [parametricHessian_eq μ g (noiseStd g) (b ij.1) (b ij.2) p x (sqrt_pos.mpr hn),qEntry_hessian_coords W (gainPotential_contDiff μ hn)]
  have hb (i : I) : b i = basisDir i := EuclideanSpace.basisFun_apply I ℝ i
  have hδ := orthonormal_iff_ite.mp b.orthonormal ij.1 ij.2
  rw [hδ,hb,hb]; rfl

def kernel (μ : Measure (V I)) (χ g : ℝ→ℝ) (v : ℝ) (q : ℝ×(V I×V I)) : Mat I :=
  χ q.1 • fibreQ μ g (noiseStd g) (q.1,observer g v q)
omit [DecidableEq I] in
theorem kernel_measurable (μ : Measure (V I)) [IsFiniteMeasure μ] {χ : ℝ→ℝ} (hχ : Measurable χ)
    (hg : Measurable g) : Measurable (kernel μ χ g v) :=
  (hχ.comp measurable_fst).smul ((fibreQ_measurable μ hg (noiseStd_measurable hg)).comp
    (measurable_fst.prodMk (observer_measurable hg)))
omit [DecidableEq I] in
theorem kernel_integrable (μ : Measure (V I)) [IsProbabilityMeasure μ] {χ : ℝ→ℝ} (hχ : Measurable χ)
    (hB : ∀p,0≤χ p ∧ χ p≤1) (C : Chart g dg a v m η) :
    Integrable (kernel μ χ g v) ((volume.restrict (Icc a (a+1))).prod ((gainLaw μ (g v)).prod (stdGaussian (V I)))) := by
  let ν := gainLaw μ (g v)
  let : IsProbabilityMeasure ν := probability μ _
  have hvv : v∈Icc a v := ⟨by linarith [C.gap],le_rfl⟩
  have hg1 := (C.bounds hvv).1
  refine fibreQ_clock_integrable μ ν (volume.restrict (Icc a (a+1))) C.measurable (noiseStd_measurable C.measurable)
    (observer g v) (observer_measurable C.measurable) (C:=v/η) ?_ χ hχ hB
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
  have hp' : p∈Icc a v := ⟨hp.1,hp.2.trans C.gap.le⟩
  obtain ⟨hn,hb,hv⟩ := C.bounds hp'
  have hs : noiseStd g p ^ 2=1-(g p)^2 := sq_sqrt hn.le
  refine ⟨sqrt_pos.mpr hn,hs ▸ hb.trans hv,?_⟩
  rw [hs]
  change _=HeatTail.heatLaw (VisitGainFamilyPotential.gainPrior μ (g p)) (1-(g p)^2)
  rw [←gainLaw_eq_heatLaw]
  exact observed μ C.toWindow hp (by nlinarith [sq_nonneg (g v-1)])
def average (μ : Measure (V I)) (χ g : ℝ→ℝ) (a v : ℝ) (x : V I) : Mat I :=
  upperAverage (volume.restrict (Icc a (a+1))) (stdGaussian (V I)) (kernel μ χ g v) x
omit [DecidableEq I] in
theorem average_measurable (μ : Measure (V I)) [IsFiniteMeasure μ] {χ : ℝ→ℝ} (hχ : Measurable χ) (hg : Measurable g) :
    Measurable (average μ χ g a v) := upperAverage_measurable _ _ _ (kernel_measurable μ hχ hg)
def payoff (μ : Measure (V I)) (f : V I→Mat I) (g : ℝ→ℝ) (v p : ℝ) :=
  ∫ z : V I×V I, momentumPair (gainPotential μ (g p)) (observer g v (p,z)) (f z.1)
    ∂((gainLaw μ (g v)).prod (stdGaussian (V I)))
theorem pairing (μ : Measure (V I)) [IsProbabilityMeasure μ] {χ : ℝ→ℝ} (hχ : Measurable χ) (hB : ∀p,0≤χ p ∧ χ p≤1)
    (C : Chart g dg a v m η) {f : V I→Mat I} (hf : StronglyMeasurable f) {M : ℝ} (hF : ∀x,‖f x‖≤M) :
    (∫x, markFunctional (f x) (average μ χ g a v x) ∂gainLaw μ (g v)) =
      ∫p in Icc a (a+1),χ p*payoff μ f g v p := by
  let ν := gainLaw μ (g v)
  let : IsProbabilityMeasure ν := probability μ _
  have hI := kernel_integrable μ hχ hB C
  let B := fun x => markFunctional (f x)
  have hb : StronglyMeasurable B := markFunctional_continuous.comp_stronglyMeasurable hf
  have hc (x : V I) : ‖B x‖ ≤ (Fintype.card I:ℝ)^2*M :=
    (markFunctional_norm (f x)).trans (mul_le_mul_of_nonneg_left (hF x) (sq_nonneg _))
  change (∫x, B x (upperAverage (volume.restrict (Icc a (a+1))) (stdGaussian (V I)) (kernel μ χ g v) x) ∂ν) = _
  rw [(upperAverage_payoff _ ν _ _ hI B hb hc).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
  unfold payoff; rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change markFunctional (f z.1) (χ p • fibreQ μ g (noiseStd g) (p,observer g v (p,z)))=_
    rw [map_smul,smul_eq_mul,matrix_eq μ (C.bounds (show p∈Icc a v from ⟨hp.1,hp.2.trans C.gap.le⟩)).1,markFunctional_apply]
    rfl
end
end ColdStartV13.VisitGeneralGainMatrix
#print axioms ColdStartV13.VisitGeneralGainMatrix.kernel_integrable
#print axioms ColdStartV13.VisitGeneralGainMatrix.pairing
