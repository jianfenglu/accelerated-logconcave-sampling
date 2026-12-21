import ColdStartV13.VisitGaussianV0704Step92DecoderTestTelescope
import ColdStartV13.ModerateDecoderGaussian

namespace ColdStartV13.VisitGaussianV0704Step94DecoderSmoothTest
open MeasureTheory ProbabilityTheory
open ColdStartV13.ApproxLMCTransfer ColdStartV13.ModerateDecoderGaussian
open ColdStartV13.TVTransfer
open ColdStartV13.VisitGaussianV0704Step92DecoderTestTelescope (TestClose)
open scoped BoundedContinuousFunction ENNReal NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def reader (s : ℝ) (S : Set E) (x : E) : ℝ :=
  (gaussianStep (id : E→E) (s^2) x).real S

private theorem smooth_dirac {s : ℝ} (hs : 0<s) (x : E) :
    smooth (Measure.dirac x) s=gaussianStep (id : E→E) (s^2) x := by
  let K := gaussianStep (id : E→E) (s^2)
  let : IsMarkovKernel K := gaussianStep_markov id measurable_id _
  rw [smooth_eq_comp _ hs.le]
  ext S hS
  change ((Measure.dirac x).bind K) S=K x S
  rw [Measure.bind_apply hS K.aemeasurable,lintegral_dirac]

private theorem event_from_diracs {s : ℝ} (hs : 0<s) (x y : E) :
    eventTV (gaussianStep (id : E→E) (s^2) x) (gaussianStep (id : E→E) (s^2) y)≤
      ‖x-y‖/(2*s) := by
  let ν := Measure.dirac (0:ℝ)
  have hI : Integrable (fun _ : ℝ=>‖x-y‖^2) ν := integrable_const _
  have H := gaussian_coupled_smoothing ν (fun _=>x) (fun _=>y) measurable_const measurable_const hs hI
  simpa [ν,Measure.map_const,smooth_dirac hs,Real.sqrt_sq (norm_nonneg (x-y))] using H

private theorem reader_lip {s : ℝ} (hs : 0<s) (S : Set E) (hS : MeasurableSet S) :
    LipschitzWith (⟨(2*s)⁻¹,by positivity⟩ : ℝ≥0) (reader s S) := by
  let : IsMarkovKernel (gaussianStep (id : E→E) (s^2)) := gaussianStep_markov id measurable_id _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,Real.norm_eq_abs,dist_eq_norm]
  exact ((eventDiff_le_eventTV _ _ hS).trans (event_from_diracs hs x y)).trans_eq (by
    change _=(2*s)⁻¹*‖x-y‖
    rw [div_eq_mul_inv,mul_comm])

private theorem reader_bound (s : ℝ) (S : Set E) (x : E) : ‖reader s S x‖≤1 := by
  let : IsMarkovKernel (gaussianStep (id : E→E) (s^2)) := gaussianStep_markov id measurable_id _
  have hn : 0≤reader s S x := measureReal_nonneg
  rw [Real.norm_of_nonneg hn]
  exact (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ

private theorem event_integral (p : Measure E) [IsProbabilityMeasure p] {s : ℝ} (hs : 0<s)
    (S : Set E) (hS : MeasurableSet S) :
    (smooth p s).real S=∫ x,reader s S x ∂p := by
  let K := gaussianStep (id : E→E) (s^2)
  let : IsMarkovKernel K := gaussianStep_markov id measurable_id _
  rw [smooth_eq_comp _ hs.le]
  change (((p.bind K) S).toReal)=∫ x,(K x S).toReal ∂p
  rw [Measure.bind_apply hS K.aemeasurable]
  exact (integral_toReal (K.measurable_coe hS).aemeasurable
    (ae_of_all _ fun x=>measure_lt_top (K x) S)).symm

/-- Gaussian smoothing acts on each event by a bounded 1/(2s)-Lipschitz
function, with the sharp conditional Pinsker constant. It therefore
consumes the exact native bounded-test telescoping inequalities without
an extra measurable choice of optimizers at intermediate states. -/
theorem actual (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {s e : ℝ} (hs : 0<s) (h : TestClose p q e) :
    eventTV (smooth p s) (smooth q s)≤e/(2*s) := by
  let : IsProbabilityMeasure (smooth p s) := smooth_probability p s
  let : IsProbabilityMeasure (smooth q s) := smooth_probability q s
  apply eventTV_le_of_eventDiff_le _ _
  intro S hS
  let L : ℝ≥0 := ⟨(2*s)⁻¹,by positivity⟩
  let f : E→ᵇℝ := BoundedContinuousFunction.ofNormedAddCommGroup (reader s S)
    (reader_lip hs S hS).continuous 1 (reader_bound s S)
  have hL : 0<L := by change 0<(2*s)⁻¹;positivity
  rw [event_integral p hs S hS,event_integral q hs S hS]
  exact (h f hL (reader_lip hs S hS)).trans_eq (by change (2*s)⁻¹*e=_;rw [div_eq_mul_inv,mul_comm])

end
end ColdStartV13.VisitGaussianV0704Step94DecoderSmoothTest
#print axioms ColdStartV13.VisitGaussianV0704Step94DecoderSmoothTest.actual
