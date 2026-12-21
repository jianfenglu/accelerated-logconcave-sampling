import ColdStartV13.VisitPathMetric
import ColdStartV13.ModerateDecoderLocal

/-! Gaussian smoothing on the actual primal W₂ distance. Passing the
Pinsker estimate through the infimum requires no optimal plan. -/
namespace ColdStartV13.VisitPathDecoder
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitPathMetric ColdStartV13.TransportFromLSI
open ColdStartV13.ModerateDecoderGaussian ColdStartV13.ModerateDecoderLocal
open ColdStartV13.TVTransfer ColdStartV13.GaussianPosterior ColdStartV13.GibbsCurvature
open scoped ENNReal NNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem displacement_eq_sqrt {π : Measure (E×E)}
    (h : Integrable (fun z : E×E => ‖z.1-z.2‖^2) π) :
    planDisplacement π = ENNReal.ofReal (Real.sqrt (∫ z, ‖z.1-z.2‖^2 ∂π)) := by
  have h' : Integrable (fun z : E×E => ‖z.1-z.2‖^2/2) π := h.div_const _
  have hn : 0 ≤ ∫ z : E×E, ‖z.1-z.2‖^2 ∂π := integral_nonneg (fun _ => sq_nonneg _)
  have ht : ∫⁻ z, ENNReal.ofReal (halfQuadraticCost z.1 z.2) ∂π =
      ENNReal.ofReal ((∫ z : E×E, ‖z.1-z.2‖^2 ∂π)/2) := by
    unfold halfQuadraticCost
    rw [← ofReal_integral_eq_lintegral_ofReal h' (Filter.Eventually.of_forall fun _ => by positivity),
      integral_div]
  apply (ENNReal.orderIsoRpow 2 (by norm_num)).injective
  change planDisplacement π^(2:ℝ) = (ENNReal.ofReal (Real.sqrt (∫ z : E×E, ‖z.1-z.2‖^2 ∂π)))^(2:ℝ)
  rw [ENNReal.rpow_two,ENNReal.rpow_two,planDisplacement_sq,ht,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt hn,
    ← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  congr 1
  ring

theorem smoothing_le_distance (p q : Measure E) [IsProbabilityMeasure p]
    {s : ℝ} (hs : 0<s) :
    ENNReal.ofReal (2*s*eventTV (smooth p s) (smooth q s)) ≤ distance p q := by
  apply le_iInf
  intro π
  have hπ : IsProbabilityMeasure π.1 := by
    constructor
    have hh := congrArg (fun μ : Measure E => μ Set.univ) π.2.1
    simpa only [Measure.fst,Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,
      measure_univ] using hh
  let := hπ
  by_cases hfin : planDisplacement π.1 = ⊤
  · rw [hfin]
    exact le_top
  have h2 : MemLp (fun z : E×E => z.1-z.2) 2 π.1 :=
    lt_top_iff_ne_top.mpr hfin
  have hi := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2
  have h := gaussian_coupled_smoothing π.1 Prod.fst Prod.snd measurable_fst measurable_snd hs hi
  change eventTV (smooth π.1.fst s) (smooth π.1.snd s) ≤ _ at h
  rw [π.2.1,π.2.2] at h
  rw [displacement_eq_sqrt hi]
  exact ENNReal.ofReal_le_ofReal (by linarith only [(le_div_iff₀ (show 0<2*s by positivity)).mp h])

theorem gaussian_smoothing_cost (p q : Measure E) [IsProbabilityMeasure p]
    {s M : ℝ} (hs : 0<s) (hM : 0≤M) (h : distance p q ≤ ENNReal.ofReal M) :
    eventTV (smooth p s) (smooth q s) ≤ M/(2*s) := by
  have hh := (ENNReal.ofReal_le_ofReal_iff hM).mp ((smoothing_le_distance p q hs).trans h)
  exact (le_div_iff₀ (by positivity : 0<2*s)).2 (by linarith only [hh])

/-- Exact version of the manuscript decoder conversion. Only the actual
quadratic transport bound for the leaf remains for callers. -/
theorem actual_unit_decoder_tv {F : E→ℝ} (hF : Differentiable ℝ F)
    (hconv : ConvexOn ℝ Set.univ F) {a : ℝ≥0} (hG : LipschitzWith a (gradient F))
    (hI : Integrable (fun x => Real.exp (-F x)) (volume : Measure E)) (x : E) {s : ℝ} (hs : 0<s)
    (leaf : Measure E) [IsProbabilityMeasure leaf]
    (hW : let : IsProbabilityMeasure (gibbs F) := gibbs_probability hI
      distance leaf (posteriorKernel (gibbs F) 1 x) ≤
        ENNReal.ofReal (s^2*(√(Module.finrank ℝ E:ℝ)+‖x‖))) :
    let : IsProbabilityMeasure (gibbs F) := gibbs_probability hI
    eventTV (smooth leaf s) (posteriorKernel (gibbs F) 1 x) ≤
      s/2*(√(Module.finrank ℝ E:ℝ)+‖x‖+√((1+(a:ℝ))*Module.finrank ℝ E)) := by
  intro hp
  let post := posteriorKernel (gibbs F) 1 x
  let : IsMarkovKernel (posteriorKernel (gibbs F) (1:ℝ)) := posteriorKernel_markov (gibbs F) one_pos
  let : IsProbabilityMeasure post := inferInstance
  let : IsProbabilityMeasure (smooth leaf s) := smooth_probability _ _
  let : IsProbabilityMeasure (smooth post s) := smooth_probability _ _
  have h := gaussian_smoothing_cost leaf post hs (by positivity) hW
  have hB := unitPosterior_blur_tv hF hconv hG hI x hs.le
  refine ((eventTV_triangle (smooth leaf s) (smooth post s) post).trans (add_le_add h hB)).trans_eq ?_
  field_simp

end
end ColdStartV13.VisitPathDecoder

#print axioms ColdStartV13.VisitPathDecoder.smoothing_le_distance
#print axioms ColdStartV13.VisitPathDecoder.actual_unit_decoder_tv
