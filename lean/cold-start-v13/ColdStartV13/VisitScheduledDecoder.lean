import ColdStartV13.VisitDecoderSchedule
import ColdStartV13.VisitPathDecoder
import ColdStartV13.VisitLeafDecoder

/-! Source decoder §5: combine the actual leaf coupling, finite path
fit and Gaussian blur at ε₀, with the unconditioned Gaussian center
moment budget supplied by the source comparison traversal. -/
namespace ColdStartV13.VisitScheduledDecoder
open MeasureTheory ProbabilityTheory InnerProductSpace GaussianConvolution
open ColdStartV13.VisitDecoderSchedule ColdStartV13.VisitPathDecoder
open ColdStartV13.VisitLeafDecoder ColdStartV13.VisitPathMetric ColdStartV13.VisitRMS
open ColdStartV13.ModerateDecoderLocal ColdStartV13.ModerateDecoderGaussian
open ColdStartV13.GaussianPosterior ColdStartV13.GibbsCurvature ColdStartV13.TVTransfer
open scoped ENNReal NNReal ProbabilityTheory
noncomputable section
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The real first-leaf decoder, after the explicit physical fit and
moment certificates. The radius, local path budget and terminal RMS
have the manuscript's exponents; the final smoothing has exact scale
ε₀. This is not a proof of the remaining fit certificate itself. -/
theorem original_decoder_bound {F : E→ℝ} (hF : Differentiable ℝ F)
    {α : ℝ} (hα : 0<α) (hSC : StrongConvexOn Set.univ α F)
    (hMode : ∀ x, F 0≤F x) {a : ℝ≥0} (ha : a≤1) (hLip : LipschitzWith a (gradient F))
    {q e r : ℝ} {H K p : ℕ} (hq : 0<q) (hq₂ : q≤1/2) (h4 : 4∣K)
    (hK : 4*(p+4)≤K) (he : e=q^(K/4))
    (hr : 0<r) (hr1 : r≤q^(K-2)) (hH : H≤K)
    (η : ℕ→ℝ) (hη₀ : ∀ i<H, 0≤η i) (hη : ∀ i<H, η i≤e^8)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω→E} (hX : Measurable X)
    (hY : Measurable Y) (hLX : MemLp X 2 μ) (hD : MemLp (fun z => Y z-X z) 2 μ)
    (x₀ : E) :
    let M := 1+√(Module.finrank ℝ E:ℝ)+‖x₀‖
    let : IsProbabilityMeasure (gibbs F) := gibbs_probability
      (gibbs_integrable_of_mode hα hSC hF.continuous 0 hMode)
    rms μ (fun z => Y z-X z) ≤ e^3*M →
    (∫ z, ‖X z‖^2 ∂μ) ≤ ((q^p)⁻¹*M)^2 →
    distance (posteriorKernel (gibbs F) r ∘ₘ μ.map X) (posterior (gibbs F) 1 x₀) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range H, η i) →
    eventTV (smooth (μ.map Y) e) (posterior (gibbs F) 1 x₀) ≤ 2*e*M := by
  intro M hp hD3 hMoment hPath
  let := hp
  let leaf := μ.map Y
  let post := posterior (gibbs F) 1 x₀
  let : IsProbabilityMeasure leaf := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure post := (ColdStartV13.PosteriorMoments.position_memLp
    (gibbs F) (by norm_num : (0:ℝ)<1) x₀).1
  let : IsProbabilityMeasure (smooth leaf e) := smooth_probability _ _
  let : IsProbabilityMeasure (smooth post e) := smooth_probability _ _
  have hM : 1≤M := by unfold M; linarith only [Real.sqrt_nonneg (Module.finrank ℝ E:ℝ),norm_nonneg x₀]
  have hd : 0≤(Module.finrank ℝ E:ℝ) := by positivity
  have hMd : √(Module.finrank ℝ E:ℝ)≤M := by unfold M; linarith only [norm_nonneg x₀]
  have he0 : 0<e := by rw [he]; positivity
  have ha1 : (a:ℝ)≤1 := by exact_mod_cast ha
  have ha0 : 0≤(a:ℝ) := NNReal.coe_nonneg _
  have hDist := leaf_to_unit_posterior hF hα hSC hMode hLip hr μ hX hY hLX hD x₀
    (Finset.sum_nonneg fun i hi => hη₀ i (Finset.mem_range.mp hi)) hPath
  have hR := leaf_radial_budget hq hq₂ h4 hK he ha0 ha1 hr.le hr1 hd hMd
    (integral_nonneg (fun _ => sq_nonneg _)) hMoment
  have hSum := path_fit_budget hq hq₂ hH h4 he η hη
  have hE2 : distance leaf post ≤ ENNReal.ofReal (e^2*M) :=
    hDist.trans (ENNReal.ofReal_le_ofReal (final_decoder_budget hq hq₂ (by omega) he hM hD3 hR hSum))
  have hSm := gaussian_smoothing_cost leaf post he0 (by positivity : 0≤e^2*M) hE2
  have hB := unitPosterior_blur_tv hF (hSC.convexOn (fun _ => by dsimp only [Pi.zero_apply]; positivity)) hLip
    (gibbs_integrable_of_mode hα hSC hF.continuous 0 hMode) x₀ he0.le
  change eventTV (smooth (posteriorKernel (gibbs F) 1 x₀) e) (posteriorKernel (gibbs F) 1 x₀) ≤ _ at hB
  rw [posteriorKernel_apply] at hB
  change eventTV (smooth post e) post ≤ _ at hB
  have hSQ : √((1+(a:ℝ))*(Module.finrank ℝ E))≤2*M := by
    calc
      _ ≤ √(4*(Module.finrank ℝ E)) := Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right (by linarith only [ha1]) hd)
      _ = 2*√(Module.finrank ℝ E:ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show √(4:ℝ)=2 by
          rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]]
      _ ≤ _ := mul_le_mul_of_nonneg_left hMd (by norm_num)
  have hSm' : eventTV (smooth leaf e) (smooth post e)≤e*M/2 := hSm.trans_eq (by field_simp)
  have hB' := hB.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSQ he0.le) (by norm_num : (0:ℝ)≤2))
  exact ((eventTV_triangle (smooth leaf e) (smooth post e) post).trans
    (add_le_add hSm' hB')).trans (by nlinarith only [mul_nonneg he0.le (zero_le_one.trans hM)])

end
end ColdStartV13.VisitScheduledDecoder

#print axioms ColdStartV13.VisitScheduledDecoder.original_decoder_bound
