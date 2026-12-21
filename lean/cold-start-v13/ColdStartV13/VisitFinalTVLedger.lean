import ColdStartV13.ModerateScheduledTV

/-! Exact finite TV ledger for the source first-leaf decoder.
Its bound is integrated at equilibrium, not on the actual iterate.
All three positive errors use source `eventTV`, not the doubled norm. -/
namespace ColdStartV13.VisitFinalTVLedger
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Real
open ColdStartV13.ModerateDecoderTransfer ColdStartV13.ModerateDecoderMoments
open ColdStartV13.ModerateDecoderGaussian ColdStartV13.ModerateFinalBudget
open ColdStartV13.GibbsCurvature ColdStartV13.Precision ColdStartV13.TVTransfer
open scoped ENNReal NNReal ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem equilibrium_firstLeaf (prior : Measure E) [IsProbabilityMeasure prior]
    {e R : ℝ} (he : 0≤e) (hR : 0<R) (hd : √(Module.finrank ℝ E:ℝ)≤R)
    (hI : Integrable (fun x => ‖x‖^2) (observation prior))
    (hM : (∫ x, ‖x‖^2 ∂(observation prior))≤R^2) :
    Integrable (fun w : E×E => 4*e*(√(Module.finrank ℝ E:ℝ)+‖w.1‖)) (stationary prior) ∧
    (∫ w : E×E, 4*e*(√(Module.finrank ℝ E:ℝ)+‖w.1‖) ∂stationary prior)≤8*e*R := by
  let : IsProbabilityMeasure (observation prior) := smooth_probability prior 1
  obtain ⟨hN,hMean⟩ := mean_norm_le hR hI hM
  have hC : Integrable (fun w : E×E => ‖w.1‖) (stationary prior) := hN.comp_fst (stdGaussian E)
  let : IsProbabilityMeasure (stationary prior) := stationary_probability prior
  refine ⟨((integrable_const _).add hC).const_mul _,?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) hC,
    integral_const,probReal_univ,one_smul]
  have hfst := integral_fun_fst (μ:=observation prior) (ν:=stdGaussian E) (fun x : E => ‖x‖)
  simp only [probReal_univ,one_smul] at hfst
  unfold stationary
  rw [hfst]
  have hh := mul_le_mul_of_nonneg_left (add_le_add hd hMean) (show 0≤4*e by positivity)
  linarith only [hh]

theorem terminal_TV_ledger (prior : Measure E) [IsProbabilityMeasure prior]
    (ρ ν : ℕ→Measure (E×E)) [∀ i, IsProbabilityMeasure (ρ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (A K : ℕ→Kernel (E×E) (E×E)) [∀ i, IsMarkovKernel (A i)] [∀ i, IsMarkovKernel (K i)]
    (decoder : Kernel (E×E) E) [IsMarkovKernel decoder]
    (n : ℕ) {e R : ℝ} (he : 0<e) (he₁ : e≤1) (hR : 0<R)
    (hsmall : (n:ℝ)+R≤e^(-(1/16:ℝ)))
    (hinit : ρ 0=ν 0) (hρ : ∀ j<n, ρ (j+1)=A j ∘ₘ ρ j)
    (hν : ∀ j<n, ν (j+1)=K j ∘ₘ ν j)
    (hphysical : ∀ j<n, ∀ᵐ x ∂ν j,
      eventTV (A j x) (K j x)≤e^2*(1+‖x.1‖+‖x.2‖))
    (hmom : ∀ j<n, Integrable (fun x : E×E => ‖x.1‖^2+‖x.2‖^2) (ν j) ∧
      (∫ x, ‖x.1‖^2+‖x.2‖^2 ∂ν j)≤324*R^2)
    (hdI : Integrable (fun x => ‖x‖^2) (observation prior))
    (hdM : (∫ x, ‖x‖^2 ∂observation prior)≤R^2)
    (hd : √(Module.finrank ℝ E:ℝ)≤R)
    (hdecode : ∀ᵐ w ∂stationary prior,
      eventTV (decoder w) (idealDecoder prior w)≤4*e*(√(Module.finrank ℝ E:ℝ)+‖w.1‖))
    (hKL : klDiv (ν n) (stationary prior)≤ENNReal.ofReal (2*e)) :
    eventTV (decoder ∘ₘ ρ n) prior≤173*√e := by
  let : IsMarkovKernel (idealDecoder prior) := idealDecoder_markov prior
  let : IsProbabilityMeasure (stationary prior) := stationary_probability prior
  let err := fun (_ : ℕ) (x : E×E) => e^2*(1+‖x.1‖+‖x.2‖)
  let derr := fun w : E×E => 4*e*(√(Module.finrank ℝ E:ℝ)+‖w.1‖)
  have hP (j : ℕ) (hj : j<n) := phase_error_expectation (ν j) (e:=e) hR (hmom j hj).1 (hmom j hj).2
  have hD := equilibrium_firstLeaf prior he.le hR hd hdI hdM
  have ht := (eventTV_le_sqrt_of_klDiv_le (show 0≤2*e by positivity) hKL).trans_eq
    (show √(2*e/2)=√e by congr 1; ring)
  have hsum : (∑ j∈Finset.range n, ∫ x, err j x ∂ν j)≤(n:ℝ)*e^2*(1+163*R) := by
    calc
      _ ≤ ∑ j∈Finset.range n, e^2*(1+(1+324/2)*R) :=
        Finset.sum_le_sum fun j hj => (hP j (Finset.mem_range.mp hj)).2
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  rw [← idealDecoder_recovers prior]
  have hTV := eventTV_transfer ρ ν A K decoder (idealDecoder prior) (stationary prior) err derr n hinit
    hρ hν (fun j hj => (hP j hj).1) hphysical hD.1 hdecode
  refine (hTV.trans (add_le_add (add_le_add ht hsum) hD.2)).trans ?_
  have hNum := numerical_transfer he he₁ (show 0≤(n:ℝ) by positivity) hR.le
    (show 0≤(163:ℝ) by norm_num) (show 0≤(8:ℝ) by norm_num) hsmall
  convert hNum using 1; ring

end
end ColdStartV13.VisitFinalTVLedger

#print axioms ColdStartV13.VisitFinalTVLedger.equilibrium_firstLeaf
#print axioms ColdStartV13.VisitFinalTVLedger.terminal_TV_ledger
