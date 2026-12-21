import ColdStartV13.LipschitzLSIExtension
import ColdStartV13.WeightedGibbsEntropy

/-!
# Quadratic transport for the genuine C¹,¹ Gibbs reference

The checked Gaussian/Fisher relative LSI supplies the inequality on
smooth bounded log densities. A normalized bounded exponential tilt
discharges all test-law moments and KL finiteness, then the audited
mollification extends it to bounded Lipschitz tests. No Hopf–Lax
hypothesis or abstract LSI premise remains for this actual Gibbs class.
-/
namespace ColdStartV13.GibbsLipschitzTransport
open MeasureTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.FisherZeroGibbs
open ColdStartV13.WeightedGibbsEntropy ColdStartV13.LipschitzLSIExtension
open ColdStartV13.TransportFromLSI ColdStartV13.TransportOfLipschitzLSI
open scoped ENNReal NNReal Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem gibbs_C11_exponentialTestInequality {V w : E → ℝ} {m M : ℝ} {A B : ℝ≥0}
    (hm : 0 < m) (hmB : m ≤ (B:ℝ)) (hV : Differentiable ℝ V)
    (hBV : LipschitzWith B (fderiv ℝ V))
    (hsc : StrongConvexOn Set.univ m V)
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hq : MemLp (id : E → E) 4 (gibbs V))
    (hw : Differentiable ℝ w) (hAw : LipschitzWith A (fderiv ℝ w))
    (hwB : ∀ x, ‖w x‖ ≤ M) :
    exponentialTestInequality (gibbs V) m w := by
  let q := gibbs V
  let W (x : E) := Real.exp (w x)
  let U (x : E) := V x - w x
  let Z := ∫ x, W x ∂q
  let : IsProbabilityMeasure q := gibbs_probability hIV
  have hWm : Measurable W := hw.continuous.measurable.exp
  have hW (x : E) : W x ∈ Icc (Real.exp (-M)) (Real.exp M) := by
    have h := abs_le.mp (by simpa only [Real.norm_eq_abs] using hwB x)
    exact ⟨Real.exp_le_exp.mpr h.1,Real.exp_le_exp.mpr h.2⟩
  have hWlog : (fun x => Real.log (W x)) = w := funext fun x => Real.log_exp (w x)
  obtain ⟨hIU,hUq⟩ := bounded_weight_gibbs_eq hV.continuous hWm hIV (Real.exp_pos (-M)) hW
  simp only [W, Real.log_exp] at hIU hUq
  have hp4 := bounded_weight_tilt_memLp_four q hq hWm (Real.exp_pos (-M)) hW
  obtain ⟨-,hfin,hEntropy⟩ := bounded_weight_tilt_facts q hWm (Real.exp_pos (-M)) hW
  simp only [W, Real.log_exp] at hp4 hfin hEntropy
  change gibbs U = q.tilted w at hUq
  rw [← hUq] at hp4 hfin hEntropy
  have hdU : Differentiable ℝ U := hV.sub hw
  have hdU' : fderiv ℝ U = fderiv ℝ V - fderiv ℝ w := funext fun x =>
    ((hV x).hasFDerivAt.sub (hw x).hasFDerivAt).fderiv
  have hLipU : LipschitzWith (B+A) (fderiv ℝ U) := by
    rw [hdU']
    exact hBV.sub hAw
  have hLSI := gaussian_gibbs_logSobolev_C11 hm hmB hdU hV hLipU hBV hsc hIU hIV
    hp4 (hq.mono_exponent (by norm_num)) hfin
  have hF : (fun x => V x-U x) = w := funext fun x => sub_sub_cancel (V x) (w x)
  rw [hF,hUq] at hLSI
  have hZpos : 0 < Z := integral_exp_pos (Integrable.of_bound hWm.aestronglyMeasurable (Real.exp M)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact (hW x).2))
  have hI : (∫ x, ‖fderiv ℝ w x‖^2 ∂(q.tilted w)) =
      (∫ x, ‖fderiv ℝ w x‖^2*W x ∂q)/Z := by
    rw [integral_tilted,← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (W x/Z) • (‖fderiv ℝ w x‖^2) = ‖fderiv ℝ w x‖^2*W x/Z
    rw [smul_eq_mul]
    ring
  rw [hI] at hLSI
  have ht := mul_le_mul_of_nonneg_left hLSI hZpos.le
  have hR : Z*( (∫ x, ‖fderiv ℝ w x‖^2*W x ∂q)/Z/(2*m)) =
      (1/(2*m))*(∫ x, ‖fderiv ℝ w x‖^2*W x ∂q) := by field_simp
  rw [hUq] at hEntropy
  change Z*(klDiv (q.tilted w) q).toReal = weightEntropy q W at hEntropy
  rw [hEntropy,hR] at ht
  unfold exponentialTestInequality
  change (∫ x, w x*W x ∂q)-Z*Real.log Z ≤ _
  unfold weightEntropy at ht
  simp_rw [W, Real.log_exp, mul_comm (Real.exp _) (w _)] at ht
  exact ht

/-- The checked C¹,¹ Gibbs LSI now applies to all original bounded
Lipschitz exponential tests, with exactly the same curvature constant. -/
theorem gibbs_C11_lipschitzExponentialLSI {V : E → ℝ} {m : ℝ} {B : ℝ≥0}
    (hm : 0 < m) (hmB : m ≤ (B:ℝ)) (hV : Differentiable ℝ V)
    (hBV : LipschitzWith B (fderiv ℝ V)) (hsc : StrongConvexOn Set.univ m V)
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hq : MemLp (id : E → E) 4 (gibbs V)) :
    LipschitzExponentialLSI (gibbs V) m := by
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  apply lipschitzLSI_of_smooth_bounded (gibbs V) (volume : Measure E) (tilted_absolutelyContinuous _ _)
  intro w M K A hM hc _ hA
  exact gibbs_C11_exponentialTestInequality hm hmB hV hBV hsc hIV hq
    (hc.differentiable (by simp)) hA hM

/-- Genuine quadratic T₂ for the C¹,¹ Gibbs reference and any
finite-second-moment probability numerator. -/
theorem gibbs_C11_quadraticTransport (p : Measure E) [IsProbabilityMeasure p]
    {V : E → ℝ} {m : ℝ} {B : ℝ≥0}
    (hm : 0 < m) (hmB : m ≤ (B:ℝ)) (hV : Differentiable ℝ V)
    (hBV : LipschitzWith B (fderiv ℝ V)) (hsc : StrongConvexOn Set.univ m V)
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hp : MemLp (id : E → E) 2 p) (hq : MemLp (id : E → E) 4 (gibbs V)) :
    ENNReal.ofReal m * primalHalfW2Sq p (gibbs V) ≤ klDiv p (gibbs V) := by
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  exact quadraticTransport_of_lipschitzLSI p (gibbs V) volume (tilted_absolutelyContinuous _ _)
    hp (hq.mono_exponent (by norm_num)) hm (gibbs_C11_lipschitzExponentialLSI hm hmB hV hBV hsc hIV hq)

end
end ColdStartV13.GibbsLipschitzTransport
