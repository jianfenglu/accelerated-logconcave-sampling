import ColdStartV13.HopfLaxPointwiseHJ
import ColdStartV13.HopfLaxTimeExtension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Actual Hamilton–Jacobi differentiation under the exponential partition

The spatially bounded affine envelope is globally Lipschitz in time.
This provides a common dominated local Lipschitz bound under the probability
integral, both on the positive-time interval and at zero. Nothing here
assumes an entropy inequality.
-/
namespace ColdStartV13.HopfLaxPartition
open Set Filter Topology MeasureTheory
open ColdStartV13.TransportFromLSI ColdStartV13.HopfLaxGeometry
open ColdStartV13.HopfLaxPointwiseHJ ColdStartV13.HopfLaxTimeExtension
open scoped BoundedContinuousFunction NNReal ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

def extendedPartition (q : Measure E) (h : ℝ) (f : E →ᵇ ℝ) (t : ℝ) : ℝ :=
  ∫ x, Real.exp (h*timeEnvelope f t x) ∂q

private theorem measurable_timeEnvelope (f : E →ᵇ ℝ) (t : ℝ) :
    Measurable (timeEnvelope f t) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hh : timeEnvelope f t = fun x => (-t)*hopfLaxAt (-f) (-t) x := funext fun x => by
      rw [timeEnvelope_reflect, timeEnvelope_eq _ (neg_pos.mpr ht)]
    rw [hh]
    obtain ⟨L,hL⟩ := hopfLax_spatial_lipschitz (-f) (neg_pos.mpr ht)
    exact hL.continuous.measurable.const_mul _
  · simpa only [show timeEnvelope f 0 = fun _ => 0 from funext (timeEnvelope_zero f)] using
      (measurable_const : Measurable (fun _ : E => (0:ℝ)))
  · have hh : timeEnvelope f t = fun x => t*hopfLaxAt f t x := funext (timeEnvelope_eq f ht)
    rw [hh]
    obtain ⟨L,hL⟩ := hopfLax_spatial_lipschitz f ht
    exact hL.continuous.measurable.const_mul _

private theorem integrable_expEnvelope (q : Measure E) [IsProbabilityMeasure q]
    (h : ℝ) (f : E →ᵇ ℝ) (t : ℝ) :
    Integrable (fun x => Real.exp (h*timeEnvelope f t x)) q := by
  refine Integrable.of_bound ((measurable_timeEnvelope f t).const_mul h).exp.aestronglyMeasurable
    (Real.exp (|h| *‖f‖*|t|)) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (timeEnvelope_abs_bound f t x) (abs_nonneg _)

omit [BorelSpace E] in
theorem extendedPartition_eq (q : Measure E) (h : ℝ)
    (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) :
    extendedPartition q h f t = hopfLaxPartition q h f t := by
  unfold extendedPartition hopfLaxPartition
  congr 1
  funext x
  rw [timeEnvelope_eq f ht, mul_assoc]

theorem extendedPartition_pos (q : Measure E) [IsProbabilityMeasure q]
    (h : ℝ) (f : E →ᵇ ℝ) (t : ℝ) : 0 < extendedPartition q h f t :=
  integral_exp_pos (integrable_expEnvelope q h f t)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem expEnvelope_dominatedLipschitz (h : ℝ) (f : E →ᵇ ℝ) (t : ℝ) :
    ∃ L : ℝ≥0, ∀ x, LipschitzOnWith L (fun s => Real.exp (h*timeEnvelope f s x))
      (Icc (t-1) (t+1)) := by
  let M := |h| *‖f‖
  let B := M*(|t|+1)
  let L := Real.exp B * M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB (s : ℝ) (hs : s ∈ Icc (t-1) (t+1)) (x : E) :
      h*timeEnvelope f s x ∈ Icc (-B) B := by
    apply abs_le.mp
    have hst : |s-t| ≤ 1 := abs_le.mpr ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
    have hst' : |s| ≤ |t|+1 := by
      have h := abs_add_le (s-t) t
      rw [sub_add_cancel] at h
      linarith only [h,hst]
    rw [abs_mul]
    calc |h| *|timeEnvelope f s x| ≤ |h| *(‖f‖*|s|) :=
           mul_le_mul_of_nonneg_left (timeEnvelope_abs_bound f s x) (abs_nonneg _)
       _ ≤ B := (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hst' hM)
  refine ⟨⟨L,hL⟩, fun x => LipschitzOnWith.of_dist_le_mul fun s hs r hr => ?_⟩
  have hloc : ∀ y ∈ Icc (-B) B, ‖deriv Real.exp y‖ ≤ Real.exp B := by
    intro y hy
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hy.2
  have h1 := (convex_Icc (-B) B).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (Real.hasDerivAt_exp y).differentiableAt) hloc (hB r hr x) (hB s hs x)
  have h2 : ‖h*timeEnvelope f s x - h*timeEnvelope f r x‖ ≤ M*|s-r| := by
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, mul_assoc]
    have htLip := (timeEnvelope_lipschitz f x).dist_le_mul s r
    rw [Real.dist_eq, Real.dist_eq] at htLip
    exact mul_le_mul_of_nonneg_left htLip (abs_nonneg _)
  rw [Real.dist_eq, Real.dist_eq]
  change |Real.exp (h*timeEnvelope f s x)-Real.exp (h*timeEnvelope f r x)| ≤ L*|s-r|
  rw [Real.norm_eq_abs] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq (by dsimp [L]; ring))

/-- Pass from true pointwise derivatives to the actual partition derivative. -/
private theorem extendedPartition_derivative (q : Measure E) [IsProbabilityMeasure q]
    (h : ℝ) (f : E →ᵇ ℝ) (t : ℝ) {D : E → ℝ} (hDm : Measurable D)
    (hD : ∀ᵐ x ∂q, HasDerivAt (fun s => Real.exp (h*timeEnvelope f s x)) (D x) t) :
    Integrable D q ∧ HasDerivAt (extendedPartition q h f) (∫ x, D x ∂q) t := by
  obtain ⟨L,hL⟩ := expEnvelope_dominatedLipschitz h f t
  have hs : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  refine hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => (L:ℝ)) hs
    (Filter.Eventually.of_forall fun s =>
      ((measurable_timeEnvelope f s).const_mul h).exp.aestronglyMeasurable)
    (integrable_expEnvelope q h f t) hDm.aestronglyMeasurable ?_ (integrable_const _) hD
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.nnabs_of_nonneg L.coe_nonneg, Real.toNNReal_coe] using hL x

theorem extendedPartition_hasDerivAt_zero [ProperSpace E] (q : Measure E) [IsProbabilityMeasure q]
    (h : ℝ) (f : E →ᵇ ℝ) :
    HasDerivAt (extendedPartition q h f) (h*(∫ x, f x ∂q)) 0 := by
  obtain ⟨-,hD⟩ := extendedPartition_derivative q h f 0
    (D := fun x => h*f x) (f.continuous.measurable.const_mul h)
    (Filter.Eventually.of_forall fun x => by
      simpa [timeEnvelope_zero] using ((timeEnvelope_hasDerivAt_zero f x).const_mul h).exp)
  simpa only [integral_const_mul] using hD

section Positive
variable [InnerProductSpace ℝ E] [ProperSpace E] [FiniteDimensional ℝ E]

omit [ProperSpace E] [FiniteDimensional ℝ E] in
private theorem hopfLaxGradientIntegrable (q : Measure E) [IsProbabilityMeasure q]
    (h : ℝ) (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => ‖fderiv ℝ (hopfLaxAt f t) x‖^2 * Real.exp (h*t*hopfLaxAt f t x)) q := by
  obtain ⟨L,hL⟩ := hopfLax_spatial_lipschitz f ht
  have hQ := hL.continuous.measurable
  refine Integrable.of_bound ((((measurable_fderiv ℝ (hopfLaxAt f t)).norm.pow_const 2).mul
    (hQ.const_mul (h*t)).exp).aestronglyMeasurable) ((L:ℝ)^2*Real.exp (|h| *t*‖f‖))
    (Filter.Eventually.of_forall fun x => ?_)
  have hQb : |hopfLaxAt f t x| ≤ ‖f‖ := abs_le.mpr (hopfLax_bounds f ht x)
  have hq : h*t*hopfLaxAt f t x ≤ |h| *t*‖f‖ :=
    (le_abs_self _).trans (by
      rw [abs_mul,abs_mul,abs_of_pos ht,mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQb ht.le) (abs_nonneg _))
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hL) 2)
    (Real.exp_le_exp.mpr hq) (Real.exp_pos _).le (by positivity)

omit [InnerProductSpace ℝ E] [ProperSpace E] [FiniteDimensional ℝ E] in
private theorem hopfLaxPotentialIntegrable (q : Measure E) [IsProbabilityMeasure q]
    (h : ℝ) (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => h*hopfLaxAt f t x * Real.exp (h*t*hopfLaxAt f t x)) q := by
  obtain ⟨L,hL⟩ := hopfLax_spatial_lipschitz f ht
  have hQ := hL.continuous.measurable
  refine Integrable.of_bound (((hQ.const_mul h).mul ((hQ.const_mul (h*t)).exp)).aestronglyMeasurable)
    (|h| *‖f‖*Real.exp (|h| *t*‖f‖)) (Filter.Eventually.of_forall fun x => ?_)
  have hQb : |hopfLaxAt f t x| ≤ ‖f‖ := abs_le.mpr (hopfLax_bounds f ht x)
  have hq : h*t*hopfLaxAt f t x ≤ |h| *t*‖f‖ :=
    (le_abs_self _).trans (by
      rw [abs_mul,abs_mul,abs_of_pos ht,mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQb ht.le) (abs_nonneg _))
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hQb (abs_nonneg _)) (Real.exp_le_exp.mpr hq)
    (Real.exp_pos _).le (by positivity)

/-- The actual Hamilton–Jacobi partition derivative for every positive
time, with no entropy or curvature premise. -/
theorem hopfLaxPartition_hasDerivAt (q H : Measure E) [IsProbabilityMeasure q] [H.IsAddHaarMeasure]
    (hq : q ≪ H) (h : ℝ) (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (hopfLaxPartition q h f)
      (hopfLaxWeightedPotential q h f t-h*t*hopfLaxWeightedEnergy q h f t/2) t := by
  let Q := hopfLaxAt f t
  let grad (x : E) := ‖fderiv ℝ Q x‖
  let A (x : E) := h*Q x * Real.exp (h*t*Q x)
  let I (x : E) := grad x^2 * Real.exp (h*t*Q x)
  let D (x : E) := A x - (h*t/2)*I x
  obtain ⟨L,hL⟩ := hopfLax_spatial_lipschitz f ht
  have hQ : Measurable Q := hL.continuous.measurable
  have hg : Measurable grad := (measurable_fderiv ℝ Q).norm
  have hD : Measurable D := ((hQ.const_mul h).mul ((hQ.const_mul (h*t)).exp)).sub
    (((hg.pow_const 2).mul ((hQ.const_mul (h*t)).exp)).const_mul _)
  have hv : ∀ᵐ x ∂q, HasDerivAt (fun s => Real.exp (h*timeEnvelope f s x)) (D x) t := by
    filter_upwards [ae_hasDerivAt_hopfLax_eq q H hq f ht] with x hx
    have hX : HasDerivAt (fun s => h*timeEnvelope f s x)
        (h*(Q x + t*(-(grad x^2)/2))) t := by
      have hEq : (fun s => h*timeEnvelope f s x) =ᶠ[𝓝 t]
          (fun s => h*(s*hopfLaxAt f s x)) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        rw [timeEnvelope_eq f hs]
      have Hx := (((hasDerivAt_id t).mul hx).const_mul h)
      have HH := Hx.congr_of_eventuallyEq hEq
      convert HH using 1
      simp [Q,grad,add_comm]
    have hh := hX.exp
    rw [timeEnvelope_eq f ht] at hh
    convert hh using 1
    dsimp [D,A,I,Q]
    rw [mul_assoc h t]
    ring
  obtain ⟨-,hv'⟩ := extendedPartition_derivative q h f t hD hv
  have heq : (∫ x, D x ∂q) = hopfLaxWeightedPotential q h f t-
      h*t*hopfLaxWeightedEnergy q h f t/2 := by
    change ∫ x, A x-(h*t/2)*I x ∂q = _
    rw [integral_sub (hopfLaxPotentialIntegrable q h f ht)
      ((hopfLaxGradientIntegrable q h f ht).const_mul (h*t/2)), integral_const_mul]
    unfold hopfLaxWeightedPotential hopfLaxWeightedEnergy
    change (∫ x, A x ∂q)-(h*t/2)*(∫ x, I x ∂q) = (∫ x, A x ∂q)-h*t*(∫ x, I x ∂q)/2
    ring
  rw [heq] at hv'
  exact hv'.congr_of_eventuallyEq
    (Filter.mem_of_superset (Ioi_mem_nhds ht) (fun s hs => (extendedPartition_eq q h f hs).symm))

end Positive

/-- Exactly the quotient in the BGL monotonicity proof is continuous
through time zero. No custom continuity assumption remains. -/
theorem hopfLaxPartition_logQuotient_continuous_on [ProperSpace E]
    (q : Measure E) [IsProbabilityMeasure q] (h : ℝ) (f : E →ᵇ ℝ) :
    ContinuousOn (fun t : ℝ => if t = 0 then h*(∫ x, f x ∂q) else
      Real.log (hopfLaxPartition q h f t)/t) (Icc 0 1) := by
  let Z := extendedPartition q h f
  have hZ0 : Z 0 = 1 := by simp [Z, extendedPartition,timeEnvelope_zero]
  have hz0 : extendedPartition q h f 0 ≠ 0 := by change Z 0 ≠ 0; rw [hZ0]; exact one_ne_zero
  have hlog : HasDerivAt (fun t => Real.log (Z t)) (h*(∫ x, f x ∂q)) 0 := by
    have hh := (extendedPartition_hasDerivAt_zero q h f).log hz0
    change HasDerivAt (fun t => Real.log (Z t)) (h*(∫ x, f x ∂q)/Z 0) 0 at hh
    simpa only [hZ0, div_one] using hh
  let F := fun t : ℝ => if t = 0 then h*(∫ x, f x ∂q) else Real.log (Z t)/t
  have hF0 : ContinuousAt F 0 := by
    rw [← continuousWithinAt_compl_self]
    change Tendsto F (𝓝[≠] 0) (𝓝 (F 0))
    have hbase : F 0 = h*(∫ x, f x ∂q) := ite_eq_left rfl
    rw [hbase]
    apply hlog.tendsto_slope.congr'
    filter_upwards [self_mem_nhdsWithin (s := ({(0:ℝ)}ᶜ : Set ℝ))] with s hs
    have hs0 : s ≠ 0 := hs
    simp [F,hs0,slope_def_field,hZ0]
  have hZcont : Continuous Z := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨L,hL⟩ := expEnvelope_dominatedLipschitz h f t
    have ht : t ∈ Icc (t-1) (t+1) := ⟨by linarith,by linarith⟩
    have hh : LipschitzOnWith L Z (Icc (t-1) (t+1)) :=
      LipschitzOnWith.of_dist_le_mul fun r hr s hs => by
        rw [dist_eq_norm, show Z r-Z s = ∫ x, Real.exp (h*timeEnvelope f r x) -
            Real.exp (h*timeEnvelope f s x) ∂q from (integral_sub
              (integrable_expEnvelope q h f r) (integrable_expEnvelope q h f s)).symm]
        have hh : ∀ᵐ x ∂q, ‖Real.exp (h*timeEnvelope f r x) -
            Real.exp (h*timeEnvelope f s x)‖ ≤ (L:ℝ)*dist r s :=
          Filter.Eventually.of_forall fun x => by
            rw [← dist_eq_norm]
            exact (hL x).dist_le_mul r hr s hs
        simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hh
    exact hh.continuousOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hF : ContinuousOn F (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hp
    · exact hF0.continuousWithinAt
    apply ContinuousAt.continuousWithinAt
    have hpos := extendedPartition_pos q h f t
    refine ((hZcont.continuousAt.log hpos.ne').div continuousAt_id hp.ne').congr ?_
    exact Filter.mem_of_superset (Ioi_mem_nhds hp) (fun s hs => by
      have hps : 0 < s := hs
      simp [F,hps.ne'])
  apply hF.congr
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hp
  · simp [F]
  · simp [F, hp.ne',Z,extendedPartition_eq q h f hp]

end
end ColdStartV13.HopfLaxPartition
