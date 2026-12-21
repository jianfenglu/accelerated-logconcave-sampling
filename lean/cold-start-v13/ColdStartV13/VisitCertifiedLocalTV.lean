import ColdStartV13.VisitPhysicalSharpTV
import ColdStartV13.VisitScheduledDecoder
import ColdStartV13.ModerateDecoderTransfer

/-! Source local mean-square fit to TV, separately for a physical step
with the genuine random length and for the first-leaf decoder. -/
namespace ColdStartV13.VisitCertifiedLocalTV
open MeasureTheory ProbabilityTheory InnerProductSpace Real GaussianConvolution
open ColdStartV13.VisitPhysicalSharpTV ColdStartV13.ModeratePhysicalTV
open ColdStartV13.VisitScheduledDecoder ColdStartV13.VisitRMS ColdStartV13.VisitPathMetric
open ColdStartV13.ModerateDecoderTransfer ColdStartV13.ModerateDecoderGaussian
open ColdStartV13.GaussianPosterior ColdStartV13.GibbsCurvature ColdStartV13.TVTransfer
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
local notation "Dim" => Module.finrank ℝ E

/-- The comparison shift uses the coupled off-tree outputs. The two
endpoint laws are not assumed close: the actual input is an L² impulse
error before adding the two independent Gaussian output noises. -/
structure PhysicalLocalFit (Q Q' : Kernel ℝ (E×E)) (w : E×E)
    (μ : Measure Ω) (e ξ s : ℝ) where
  implemented : Ω→E
  comparison : Ω→E
  hA : Measurable implemented
  hB : Measurable comparison
  readEq : Q s=(whitened μ implemented ξ).map (readPhysical w.1 (s/2) ξ)
  idealEq : Q' s=(whitened μ comparison ξ).map (readPhysical w.1 (s/2) ξ)
  hI : Integrable (fun ω => ‖implemented ω-comparison ω‖^2) μ
  hFit : (∫ ω, ‖implemented ω-comparison ω‖^2 ∂μ)≤
    ((s/2)*e^3*(1+‖w.1‖+‖w.2‖+√(Dim:ℝ)))^2

theorem physical_step_from_local_fit
    (ℓ : Measure ℝ) [IsProbabilityMeasure ℓ]
    (Q Q' : Kernel ℝ (E×E)) [IsMarkovKernel Q] [IsMarkovKernel Q']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : E×E)
    {e ξ N R : ℝ} (he : 0<e) (he₁ : e≤1) (hξ : 0<ξ)
    (hR : √(Dim:ℝ)≤R) (hN : ξ⁻¹≤N) (hSmall : N+R≤e^(-(1/16:ℝ)))
    (hs : ∀ᵐ s ∂ℓ, 0≤s ∧ s≤1)
    (hFit : ∀ᵐ s ∂ℓ, Nonempty (PhysicalLocalFit Q Q' w μ e ξ s)) :
    eventTV (Q ∘ₘ ℓ) (Q' ∘ₘ ℓ)≤e^2*(1+‖w.1‖+‖w.2‖) := by
  let M := 1+‖w.1‖+‖w.2‖
  have hM : 1≤M := by dsimp [M]; linarith only [norm_nonneg w.1,norm_nonneg w.2]
  have hg : ∀ᵐ s ∂ℓ, eventTV (Q s) (Q' s)≤e^2*M := by
    filter_upwards [hs,hFit] with s hs hsfit
    obtain ⟨h⟩ := hsfit
    rw [h.readEq,h.idealEq]
    exact physical_local_tv_sharp μ h.implemented h.comparison h.hA h.hB he he₁ hξ hR hN hSmall
      (by linarith only [hs.1]) (by linarith only [hs.2]) hM w.1 h.hI h.hFit
  have h := eventTV_comp_pair_le Q Q' ℓ (fun _ => e^2*M) (integrable_const _) hg
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

/-- The source first-leaf decoder bound, using the exact local path
certificate and the true center-to-executed-leaf terminal RMS. -/
theorem decoder_from_path_fit {F : E→ℝ} (hF : Differentiable ℝ F)
    {α : ℝ} (hα : 0<α) (hSC : StrongConvexOn Set.univ α F)
    (hMode : ∀ x, F 0≤F x) {a : ℝ≥0} (ha : a≤1)
    (hLip : LipschitzWith a (gradient F))
    {q e r : ℝ} {H K p : ℕ} (hq : 0<q) (hq₂ : q≤1/2) (h4 : 4∣K)
    (hK : 4*(p+4)≤K) (he : e=q^(K/4))
    (hr : 0<r) (hr1 : r≤q^(K-2)) (hH : H≤K)
    (η : ℕ→ℝ) (hη₀ : ∀ i<H, 0≤η i) (hη : ∀ i<H, η i≤e^8)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω→E} (hX : Measurable X) (hY : Measurable Y)
    (hLX : MemLp X 2 μ) (hD : MemLp (fun z => Y z-X z) 2 μ)
    (w : E×E) (hd : 1≤Dim) (D : Kernel (E×E) E)
    (hLaw : D w=smooth (μ.map Y) e) :
    let M := 1+√(Dim:ℝ)+‖w.1‖
    let : IsProbabilityMeasure (gibbs F) := gibbs_probability
      (gibbs_integrable_of_mode hα hSC hF.continuous 0 hMode)
    rms μ (fun z => Y z-X z)≤e^3*M →
    (∫ z, ‖X z‖^2 ∂μ)≤((q^p)⁻¹*M)^2 →
    distance (posteriorKernel (gibbs F) r ∘ₘ μ.map X) (posterior (gibbs F) 1 w.1)≤
      ENNReal.ofReal (∑ i∈Finset.range H, η i) →
    eventTV (D w) (idealDecoder (gibbs F) w)≤4*e*(√(Dim:ℝ)+‖w.1‖) := by
  intro M inst hRMS hM hFit
  let : IsProbabilityMeasure (gibbs F) := inst
  have ht := original_decoder_bound hF hα hSC hMode ha hLip hq hq₂ h4 hK he hr hr1 hH η hη₀ hη
    μ hX hY hLX hD w.1 hRMS hM hFit
  rw [hLaw,idealDecoder,Kernel.comap_apply,posteriorKernel_apply]
  have hd' : (1:ℝ)≤√(Dim:ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have he' : 0≤e := by rw [he]; positivity
  have hP : M≤2*(√(Dim:ℝ)+‖w.1‖) := by dsimp [M]; linarith only [hd',norm_nonneg w.1]
  exact ht.trans ((mul_le_mul_of_nonneg_left hP (by positivity : 0≤2*e)).trans_eq (by ring))

end
end ColdStartV13.VisitCertifiedLocalTV

#print axioms ColdStartV13.VisitCertifiedLocalTV.physical_step_from_local_fit
#print axioms ColdStartV13.VisitCertifiedLocalTV.decoder_from_path_fit
