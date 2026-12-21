import ColdStartV13.ModerateDecoderGaussian
import ColdStartV13.ModerateFinalBudget
import ColdStartV13.Reuse.TauCeti.ConditionalKL

/-! The finite-horizon terminal transfer of §5, with named input
certificates for the still-separate implementation and energy lemmas. -/

namespace ColdStartV13.ModerateDecoderTransfer

open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Real
open ColdStartV13.TauCetiPort
open ColdStartV13.TVTransfer ColdStartV13.GaussianPosterior
open ColdStartV13.ModerateDecoderGaussian ColdStartV13.ModerateFinalBudget
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def stationary (prior : Measure E) : Measure (E×E) := (observation prior).prod (stdGaussian E)

def idealDecoder (prior : Measure E) [IsProbabilityMeasure prior] : Kernel (E×E) E :=
  (posteriorKernel prior 1).comap Prod.fst measurable_fst

theorem idealDecoder_markov (prior : Measure E) [IsProbabilityMeasure prior] : IsMarkovKernel (idealDecoder prior) := by
  let : IsMarkovKernel (posteriorKernel prior (1:ℝ)) := posteriorKernel_markov prior one_pos
  unfold idealDecoder
  infer_instance

theorem stationary_probability (prior : Measure E) [IsProbabilityMeasure prior] :
    IsProbabilityMeasure (stationary prior) := by
  let : IsProbabilityMeasure (observation prior) := smooth_probability prior 1
  unfold stationary
  infer_instance

theorem idealDecoder_recovers (prior : Measure E) [IsProbabilityMeasure prior] :
    idealDecoder prior ∘ₘ stationary prior = prior := by
  let : IsMarkovKernel (idealDecoder prior) := idealDecoder_markov prior
  conv_rhs => rw [← exact_decoder_equilibrium prior]
  ext s hs
  rw [Measure.bind_apply hs (idealDecoder prior).aemeasurable,Measure.bind_apply hs (posteriorKernel prior 1).aemeasurable]
  unfold idealDecoder stationary
  simp_rw [Kernel.comap_apply]
  have hm : ((observation prior).prod (stdGaussian E)).fst = observation prior := by simp
  conv_rhs => rw [← hm,Measure.fst,lintegral_map ((posteriorKernel prior 1).measurable_coe hs) measurable_fst]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem mean_norm_le {p : Measure E} [IsProbabilityMeasure p] {R : ℝ} (hR : 0 < R)
    (hI : Integrable (fun x => ‖x‖^2) p) (hB : (∫ x, ‖x‖^2 ∂p) ≤ R^2) :
    Integrable (fun x => ‖x‖) p ∧ (∫ x, ‖x‖ ∂p) ≤ R := by
  have hI' : Integrable (fun x => ‖x‖) p := by
    refine ((integrable_const (1:ℝ)).add hI).mono' continuous_norm.aestronglyMeasurable ?_
    filter_upwards with x
    change ‖‖x‖‖ ≤ 1+‖x‖^2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith only [sq_nonneg (‖x‖-1)]
  refine ⟨hI',?_⟩
  have hP (x : E) : ‖x‖ ≤ R/2+‖x‖^2/(2*R) := by
    have h : ‖x‖-R/2 ≤ ‖x‖^2/(2*R) := (le_div_iff₀ (show 0 < 2*R by positivity)).2
      (by nlinarith only [sq_nonneg (‖x‖-R)])
    linarith only [h]
  have h := integral_mono hI' ((integrable_const (R/2)).add (hI.div_const (2*R))) hP
  change (∫ x, ‖x‖ ∂p) ≤ ∫ x, R/2+‖x‖^2/(2*R) ∂p at h
  rw [integral_add (integrable_const _) (hI.div_const _),integral_const,probReal_univ,one_smul,integral_div] at h
  have h' := div_le_div_of_nonneg_right hB (show 0 ≤ 2*R by positivity)
  have h'' : R^2/(2*R) = R/2 := by field_simp
  linarith only [h,h',h'']

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem phase_error_expectation (ν : Measure (E×E)) [IsProbabilityMeasure ν]
    {e R B : ℝ} (hR : 0 < R)
    (hI : Integrable (fun x : E×E => ‖x.1‖^2+‖x.2‖^2) ν)
    (hB : (∫ x, ‖x.1‖^2+‖x.2‖^2 ∂ν) ≤ B*R^2) :
    Integrable (fun x : E×E => e^2*(1+‖x.1‖+‖x.2‖)) ν ∧
      (∫ x : E×E, e^2*(1+‖x.1‖+‖x.2‖) ∂ν) ≤ e^2*(1+(1+B/2)*R) := by
  let g := fun x : E×E => ‖x.1‖+‖x.2‖
  have hg : Integrable g ν := by
    refine ((integrable_const (2:ℝ)).add hI).mono' (by unfold g; fun_prop) ?_
    filter_upwards with x
    change ‖g x‖ ≤ 2+(‖x.1‖^2+‖x.2‖^2)
    rw [Real.norm_of_nonneg (by unfold g; positivity)]
    unfold g
    nlinarith only [sq_nonneg (‖x.1‖-1),sq_nonneg (‖x.2‖-1)]
  have hpt (x : E×E) : g x ≤ R+(‖x.1‖^2+‖x.2‖^2)/(2*R) := by
    have hh : (g x-R)*(2*R) ≤ ‖x.1‖^2+‖x.2‖^2 := by
      unfold g
      nlinarith only [sq_nonneg (‖x.1‖-R),sq_nonneg (‖x.2‖-R)]
    have := (le_div_iff₀ (show 0 < 2*R by positivity)).2 hh
    linarith only [this]
  have he := integral_mono hg ((integrable_const R).add (hI.div_const (2*R))) hpt
  change (∫ x, g x ∂ν) ≤ ∫ x, R+(‖x.1‖^2+‖x.2‖^2)/(2*R) ∂ν at he
  rw [integral_add (integrable_const _) (hI.div_const _),integral_const,probReal_univ,one_smul,integral_div] at he
  have hb := div_le_div_of_nonneg_right hB (show 0 ≤ 2*R by positivity)
  have hs : (∫ x, g x ∂ν) ≤ (1+B/2)*R := by
    have hR' : B*R^2/(2*R) = B*R/2 := by field_simp
    linarith only [he,hb,hR']
  have hEq : (fun x : E×E => e^2*(1+‖x.1‖+‖x.2‖)) =
    (fun x : E×E => e^2*(1+g x)) := by funext x; unfold g; ring
  rw [hEq]
  refine ⟨((integrable_const 1).add hg).const_mul _,?_⟩
  rw [integral_const_mul,integral_add (integrable_const (1:ℝ)) hg,integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) (sq_nonneg _)

theorem equilibrium_decoder_mean (prior : Measure E) [IsProbabilityMeasure prior]
    {e R : ℝ} (he : 0 ≤ e) (hR : 0 < R) (hd : √(Module.finrank ℝ E : ℝ) ≤ R)
    (hI : Integrable (fun x => ‖x‖^2) (observation prior))
    (hM : (∫ x, ‖x‖^2 ∂(observation prior)) ≤ R^2) :
    Integrable (fun x : E×E => e*(2*√(Module.finrank ℝ E : ℝ)+‖x.1‖)) (stationary prior) ∧
      (∫ x : E×E, e*(2*√(Module.finrank ℝ E : ℝ)+‖x.1‖) ∂stationary prior) ≤ 3*e*R := by
  let : IsProbabilityMeasure (observation prior) := smooth_probability prior 1
  obtain ⟨hn,hm⟩ := mean_norm_le hR hI hM
  have hp : Integrable (fun x : E×E => ‖x.1‖) (stationary prior) := hn.comp_fst (stdGaussian E)
  let : IsProbabilityMeasure (stationary prior) := stationary_probability prior
  refine ⟨((integrable_const _).add hp).const_mul _,?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) hp,integral_const,probReal_univ,one_smul]
  have h := integral_fun_fst (μ:=observation prior) (ν:=stdGaussian E) (fun x : E => ‖x‖)
  simp only [probReal_univ,one_smul] at h
  unfold stationary
  rw [h]
  have H := mul_le_mul_of_nonneg_left (show 2*√(Module.finrank ℝ E : ℝ)+
    (∫ x, ‖x‖ ∂observation prior) ≤ 3*R by linarith only [hd,hm]) he
  linarith only [H]

theorem terminal_entropy_mixture {Y : Type*} [MeasurableSpace Y]
    (hist : Measure Y) [IsProbabilityMeasure hist] (prior : Measure (E×E)) [IsProbabilityMeasure prior]
    (ν : Kernel Y (E×E)) [IsMarkovKernel ν] {e : ℝ} (he : 0 ≤ e)
    (h : ∫⁻ y, klDiv (ν y) prior ∂hist ≤ ENNReal.ofReal (2*e)) :
    eventTV (ν ∘ₘ hist) prior ≤ √e := by
  let k := Kernel.const Y prior
  have hl : klDiv (hist ⊗ₘ ν) (hist ⊗ₘ k) ≤ ENNReal.ofReal (2*e) := by
    rw [klDiv_compProd_eq_add_lintegral,klDiv_self,zero_add]
    simpa only [k,Kernel.const_apply] using h
  have hm := klDiv_map_le (hist ⊗ₘ ν) (hist ⊗ₘ k) measurable_snd
  change klDiv (hist ⊗ₘ ν).snd (hist ⊗ₘ k).snd ≤ _ at hm
  rw [Measure.snd_compProd,Measure.snd_compProd] at hm
  simp only [k,Measure.const_comp,measure_univ,one_smul] at hm
  have ht := eventTV_le_sqrt_of_klDiv_le (by positivity) (hm.trans hl)
  convert ht using 2
  ring

/-- This is the actual form of the comparison-first finite telescope in
the manuscript. The three quantitative estimates remain named. -/
theorem impl_transfer (prior : Measure E) [IsProbabilityMeasure prior]
    (ρ ν : ℕ → Measure (E×E)) [∀ j, IsProbabilityMeasure (ρ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (A K : ℕ → Kernel (E×E) (E×E)) [∀ j, IsMarkovKernel (A j)] [∀ j, IsMarkovKernel (K j)]
    (decoder : Kernel (E×E) E) [IsMarkovKernel decoder] (n : ℕ) {e R B : ℝ}
    (he : 0 < e) (he₁ : e ≤ 1) (hR : 0 < R) (hB : 0 ≤ B)
    (hsmall : (n:ℝ)+R ≤ e^(-(1/16:ℝ)))
    (hinit : ρ 0 = ν 0)
    (hρ : ∀ j < n, ρ (j+1) = A j ∘ₘ ρ j)
    (hν : ∀ j < n, ν (j+1) = K j ∘ₘ ν j)
    (hphysical : ∀ j < n, ∀ᵐ x ∂(ν j),
      eventTV (A j x) (K j x) ≤ e^2*(1+‖x.1‖+‖x.2‖))
    (hphase : ∀ j < n, Integrable (fun x : E×E => ‖x.1‖^2+‖x.2‖^2) (ν j) ∧
      (∫ x : E×E, ‖x.1‖^2+‖x.2‖^2 ∂(ν j)) ≤ B*R^2)
    (hdI : Integrable (fun x => ‖x‖^2) (observation prior))
    (hdM : (∫ x, ‖x‖^2 ∂(observation prior)) ≤ R^2)
    (hdR : √(Module.finrank ℝ E : ℝ) ≤ R)
    (hdecode : ∀ᵐ x ∂stationary prior, eventTV (decoder x) (idealDecoder prior x) ≤
      e*(2*√(Module.finrank ℝ E : ℝ)+‖x.1‖))
    (hterminalKL : klDiv (ν n) (stationary prior) ≤ ENNReal.ofReal (2*e)) :
    eventTV (decoder ∘ₘ ρ n) prior ≤ (6+B/2)*√e := by
  let : IsMarkovKernel (idealDecoder prior) := idealDecoder_markov prior
  let : IsProbabilityMeasure (stationary prior) := stationary_probability prior
  let err := fun (_ : ℕ) (x : E×E) => e^2*(1+‖x.1‖+‖x.2‖)
  let derr := fun x : E×E => e*(2*√(Module.finrank ℝ E : ℝ)+‖x.1‖)
  have hP (j : ℕ) (hj : j<n) := phase_error_expectation (ν j) (e:=e) hR (hphase j hj).1 (hphase j hj).2
  have hE := equilibrium_decoder_mean prior he.le hR hdR hdI hdM
  have ht0 := eventTV_le_sqrt_of_klDiv_le (by positivity) hterminalKL
  have ht : eventTV (ν n) (stationary prior) ≤ √e := ht0.trans_eq (by congr 1; ring)
  have hsum : (∑ j ∈ Finset.range n, ∫ x, err j x ∂(ν j)) ≤ (n:ℝ)*e^2*(1+(1+B/2)*R) := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, e^2*(1+(1+B/2)*R) :=
        Finset.sum_le_sum fun j hj => (hP j (Finset.mem_range.mp hj)).2
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  rw [← idealDecoder_recovers prior]
  have hTV := eventTV_transfer ρ ν A K decoder (idealDecoder prior) (stationary prior) err derr n hinit hρ hν
    (fun j hj => (hP j hj).1) hphysical hE.1 hdecode
  refine (hTV.trans (add_le_add (add_le_add ht hsum) (show (∫ x, derr x ∂stationary prior) ≤ 3*e*R from hE.2))).trans ?_
  have hNum := numerical_transfer he he₁ (show 0 ≤ (n:ℝ) by positivity) hR.le
    (show 0 ≤ 1+B/2 by positivity) (show 0 ≤ (3:ℝ) by norm_num) hsmall
  convert hNum using 1; ring

end
end ColdStartV13.ModerateDecoderTransfer
