import ColdStartV13.VisitSpectralEvent
import ColdStartV13.VisitMomentumClock
import ColdStartV13.VisitMomentumPair

/-! The actual measurable spectral mark spends the verified entropy
budget when \(p\) runs in the physical shifted precision window. -/

namespace ColdStartV13.VisitSpectralClockBudget
open Real MeasureTheory ProbabilityTheory Set Finset
open ColdStartV13.VisitSpectralEvent ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitMomentumPair ColdStartV13.VisitMatrixTraceBudget
open ColdStartV13.VisitMatrixEntropyEndpoints ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.VisitRidgeContinuity ColdStartV13.VisitRegularizedKlein
open ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget
open scoped ENNReal
noncomputable section

variable {I : Type*} [Fintype I]
local notation "Vec" I:max => (EuclideanSpace ℝ I)
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ops" I:max => ((Vec I) →L[ℝ] (Vec I))

def highMark (b : ℝ) (T : Vec I → Ops I) (x : Vec I) : Mat I :=
  thresholdCoordinates b (T x)

def regularizedOUintegrand (μ : Measure (Vec I)) (f : Vec I → Mat I) (η t : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ z : (Vec I)×(Vec I), ENNReal.ofReal (2*ColdStartV13.GaussianHilbertSchmidt.hsSq
    (fderiv ℝ (fun x => rootCoordinates η (ouMark μ f t x)) (observedPair t z)))
    ∂(μ.prod (stdGaussian (Vec I)))

section Measurable
variable [MeasurableSpace (Ops I)] [BorelSpace (Ops I)]

theorem highMark_stronglyMeasurable (b : ℝ) {T : Vec I → Ops I} (hT : Measurable T) :
    StronglyMeasurable (highMark b T) :=
  (toCoordinates.continuous.measurable.comp ((spectralThreshold_measurable b).comp hT)).stronglyMeasurable

theorem true_spectral_precision_budget (μ : Measure (Vec I)) [IsProbabilityMeasure μ]
    {T : Vec I → Ops I} (hT : Measurable T) (b : ℝ) {η : ℝ} (hη : 0 < η)
    {c a u v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (ha : 10 ≤ a) (hu : a ≤ u) (huv : u < v) (hd : 0 < dimension I) :
    let f := highMark b T
    let m := meanTrace μ f
    (∫⁻ p in Icc a u, regularizedOUintegrand μ f η (ouPrecisionClock c v p)) ≤
      ENNReal.ofReal (8*v^2)*ENNReal.ofReal
        (ridgeUpper (dimension I) m η-ridgeLower (dimension I) m η) := by
  dsimp only
  have h1 := true_matrix_budget_endpoints μ (highMark b T)
    (highMark_stronglyMeasurable b hT) (C:=√(Fintype.card I:ℝ))
    (fun z => thresholdCoordinates_norm b (T z)) (fun z => thresholdCoordinates_psd b (T z)) hη hd
  exact (clock_lintegral_transfer hc₀ hc₁ ha hu huv _).trans (by
    gcongr
    exact h1)

theorem true_spectral_norm_tail_le_rank (μ : Measure (Vec I)) [IsProbabilityMeasure μ]
    {T : Vec I → Ops I} (hT : Measurable T) (b : ℝ) (hb : 0 ≤ b)
    (hSym : ∀ x, (T x).IsSymmetric)
    (hLow : ∀ x (v : Vec I), -b*‖v‖^2 ≤ inner ℝ v (T x v)) :
    μ.real {x | b < ‖T x‖} ≤ meanTrace μ (highMark b T) := by
  let f := highMark b T
  have hfI : Integrable f μ := Integrable.of_bound
    (highMark_stronglyMeasurable b hT).aestronglyMeasurable √(Fintype.card I:ℝ)
    (ae_of_all _ (fun x => thresholdCoordinates_norm b (T x)))
  have hRankI : Integrable (fun x => traceCLM (f x)) μ := traceCLM.integrable_comp hfI
  have hE : MeasurableSet {x | b < ‖T x‖} := measurableSet_lt measurable_const hT.norm
  have hRank (x : Vec I) : traceCLM (f x) = tr (spectralThreshold b (T x)) := by
    rw [traceCLM_apply]
    change tr (toOperator (toCoordinates (spectralThreshold b (T x)))) = _
    rw [toOperator_toCoordinates]
  have hP (x : Vec I) :
      {x | b < ‖T x‖}.indicator (fun _ => (1:ℝ)) x ≤ traceCLM (f x) := by
    by_cases hx : x ∈ {x | b < ‖T x‖}
    · rw [indicator_of_mem hx,hRank]
      exact spectralThreshold_trace_ge_one b (T x) ((spectralThreshold_event_iff b (T x)).1
        ((norm_large_iff_rank_positive b hb (T x) (hSym x) (hLow x)).1 hx))
    · rw [indicator_of_notMem hx,hRank,spectralThreshold_trace]
      exact sum_nonneg fun _ _ => (highBit_bounds b _).1
  have hi := integral_mono ((integrable_const (1:ℝ)).indicator hE) hRankI hP
  rw [integral_indicator hE, setIntegral_const,smul_eq_mul,mul_one] at hi
  exact hi

end Measurable

end
end ColdStartV13.VisitSpectralClockBudget
