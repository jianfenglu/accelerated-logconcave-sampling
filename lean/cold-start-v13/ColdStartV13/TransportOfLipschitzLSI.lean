import ColdStartV13.HopfLaxPartition
import ColdStartV13.QuadraticTransportDuality

/-!
# Genuine quadratic T₂ from the bounded Lipschitz log-Sobolev inequality

The assumption here is the ordinary exponential-test LSI, quantified over
all bounded Lipschitz test functions, not an assumption on the Hopf–Lax
evolution. The quadratic duality, actual HJ differentiation and zero-time
limit are separately proved.
-/
namespace ColdStartV13.TransportOfLipschitzLSI
open Set Filter Topology MeasureTheory InformationTheory
open ColdStartV13.TransportFromLSI ColdStartV13.HopfLaxGeometry
open ColdStartV13.HopfLaxPartition ColdStartV13.QuadraticTransportDuality
open scoped BoundedContinuousFunction NNReal ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The log-Sobolev inequality in density form, for bounded Lipschitz
log-densities. The normalizing constant is kept inside entropy. -/
def LipschitzExponentialLSI (q : Measure E) (h : ℝ) : Prop :=
  ∀ (w : E →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L w →
    (∫ x, w x * Real.exp (w x) ∂q) - (∫ x, Real.exp (w x) ∂q) *
      Real.log (∫ x, Real.exp (w x) ∂q) ≤
       (1/(2*h)) * ∫ x, ‖fderiv ℝ w x‖^2*Real.exp (w x) ∂q

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hopfLaxAsBCF (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ (g : E →ᵇ ℝ) (L : ℝ≥0), (∀ x, g x = hopfLaxAt f t x) ∧ LipschitzWith L g := by
  obtain ⟨L, hL⟩ := hopfLax_spatial_lipschitz f ht
  let g := BoundedContinuousFunction.ofNormedAddCommGroup (hopfLaxAt f t) hL.continuous ‖f‖
    (fun x => by rw [Real.norm_eq_abs]; exact abs_le.mpr (hopfLax_bounds f ht x))
  exact ⟨g,L,fun _ => rfl,hL⟩

omit [BorelSpace E] in
theorem lsi_hopfLax_entropy_step (q : Measure E) {h : ℝ} (hh : 0 < h)
    (hLSI : LipschitzExponentialLSI q h) (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) :
    t*hopfLaxWeightedPotential q h f t -
      hopfLaxPartition q h f t * Real.log (hopfLaxPartition q h f t) ≤
      h*t^2*hopfLaxWeightedEnergy q h f t/2 := by
  obtain ⟨g,L,hg,hL⟩ := hopfLaxAsBCF f ht
  let c := h*t
  let w : E →ᵇ ℝ := c • g
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hW : LipschitzWith (‖c‖₊*L) w := (lipschitzWith_smul c).comp hL
  have hw (x : E) : w x = c*hopfLaxAt f t x := by simp [w,hg,smul_eq_mul]
  have hw' : (fun x => w x) = fun x => c*hopfLaxAt f t x := funext hw
  have hd (x : E) : ‖fderiv ℝ w x‖^2 = c^2*‖fderiv ℝ (hopfLaxAt f t) x‖^2 := by
    change ‖fderiv ℝ (fun y => w y) x‖^2 = _
    rw [hw']
    by_cases he : DifferentiableAt ℝ (hopfLaxAt f t) x
    · rw [(he.hasFDerivAt.const_mul c).fderiv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow]
    · have hp : c ≠ 0 := mul_ne_zero hh.ne' ht.ne'
      have hnd : ¬DifferentiableAt ℝ (fun x => c*hopfLaxAt f t x) x := fun hz => by
        apply he
        have hzz := hz.const_mul c⁻¹
        simpa only [← mul_assoc, inv_mul_cancel₀ hp, one_mul] using hzz
      simp [fderiv_zero_of_not_differentiableAt he, fderiv_zero_of_not_differentiableAt hnd]
  have H := hLSI w _ hW
  simp_rw [hw,hd] at H
  have hI : (∫ x, c^2*‖fderiv ℝ (hopfLaxAt f t) x‖^2 * Real.exp (c*hopfLaxAt f t x) ∂q) =
      c^2*hopfLaxWeightedEnergy q h f t := by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    rfl
  have hp : (∫ x, c * hopfLaxAt f t x * Real.exp (c*hopfLaxAt f t x) ∂q) =
      t*hopfLaxWeightedPotential q h f t := by
    unfold hopfLaxWeightedPotential
    rw [← integral_const_mul]
    congr 1
    funext x
    dsimp [c]
    ring
  rw [hp,hI] at H
  change t*hopfLaxWeightedPotential q h f t -
    hopfLaxPartition q h f t * Real.log (hopfLaxPartition q h f t) ≤ _ at H
  have hc' : 1/(2*h)*(c^2*hopfLaxWeightedEnergy q h f t) =
      h*t^2*hopfLaxWeightedEnergy q h f t/2 := by
    dsimp [c]
    field_simp
  rwa [hc'] at H

end
section Transport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- T₂ with the exact half-W₂ coefficient, for arbitrary second-moment
numerator and an absolutely continuous reference satisfying genuine LSI.
The proof handles every original bounded-continuous dual potential. -/
theorem quadraticTransport_of_lipschitzLSI (p q H : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] [H.IsAddHaarMeasure]
    (hH : q ≪ H) (hp : MemLp (fun x : E => x) 2 p)
    (hq : MemLp (fun x : E => x) 2 q) {h : ℝ} (hh : 0 < h)
    (hLSI : LipschitzExponentialLSI q h) :
    ENNReal.ofReal h * primalHalfW2Sq p q ≤ klDiv p q :=
  primalHalfW2Sq_mul_le_klDiv_of_evolution p q hh (quadratic_Kantorovich_duality p q hp hq).le
    fun f => ⟨fun _ ht => hopfLaxPartition_hasDerivAt q H hH h f ht.1,
      fun _ ht => lsi_hopfLax_entropy_step q hh hLSI f ht.1,
      hopfLaxPartition_logQuotient_continuous_on q h f⟩

end Transport
end ColdStartV13.TransportOfLipschitzLSI
