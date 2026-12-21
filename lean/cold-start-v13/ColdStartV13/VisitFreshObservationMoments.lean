import ColdStartV13.VisitFreshAutomaticRMS
import ColdStartV13.GaussianObservationTwo
import ColdStartV13.PosteriorHessianContinuity
open private weight_le_one from ColdStartV13.PosteriorHessianContinuity
namespace ColdStartV13.VisitFreshObservationMoments
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open Set Real MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Local domination is used only for integrability; this factor can
depend on x and is never used as a uniform accuracy price. -/
private theorem cap (μ : Measure E) [IsProbabilityMeasure μ] (x : E) (r g s : ℝ) :
    ∃ C : ℝ≥0∞,C≠⊤ ∧ ∀ z,likelihoodRatio μ x r g s z≤C := by
  let D := prefactor E r*normalizer μ r x
  let A := prefactor E (r*s)/D
  refine ⟨ENNReal.ofReal |A|,ENNReal.ofReal_ne_top,fun z=>?_⟩
  let y := GaussianObservation.shiftedCenter x r g z
  let N := normalizer μ (r*s) y
  have hN : 0≤N := integral_nonneg (fun w=>Real.exp_nonneg _)
  have hN1 : N≤1 := by
    have h := integral_mono_of_nonneg (ae_of_all μ fun w=>show 0≤weight (r*s) y w from exp_nonneg _)
      (integrable_const (1:ℝ)) (ae_of_all μ fun w=>weight_le_one (r*s) y w)
    simpa [N,normalizer] using h
  apply ENNReal.ofReal_le_ofReal
  change prefactor E (r*s)*N/D≤|A|
  rw [show prefactor E (r*s)*N/D=A*N by dsimp [A];ring]
  exact (le_abs_self _).trans ((abs_mul A N).le.trans ((by rw [abs_of_nonneg hN];exact mul_le_of_le_one_right (abs_nonneg A) hN1) : abs A * abs N ≤ abs A))

private theorem dominated {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (γ : Measure X) [IsGaussian γ] (f : X→ℝ≥0∞)
    (C : ℝ≥0∞) (hC : C≠⊤) (hf : ∀ z,f z≤C) (T : X→X) (hT : Measurable T)
    (hLaw : γ.map T=γ.withDensity f) : MemLp T 2 γ := by
  have he : γ.withDensity f≤C • γ := by
    rw [←withDensity_const]
    exact withDensity_mono (ae_of_all _ hf)
  have hi : MemLp id 2 (γ.map T) := by
    rw [hLaw]
    exact MemLp.mono_measure he ((IsGaussian.memLp_id γ 2 (by norm_num)).smul_measure hC)
  exact hi.comp_of_map hT.aemeasurable

theorem scalar (μ : Measure E) [IsProbabilityMeasure μ] (x : E) {r t b : ℝ} (hr : 0<r)
    (hb : 0<b) (hvar : b^2+t^2=1) (T : E→E) (hTm : Measurable T)
    (hT : (stdGaussian E).map T=(linearObservationJoint μ x r t b).fst) : MemLp T 2 (stdGaussian E) := by
  obtain ⟨C,hC,h⟩ := cap μ x r t b
  exact dominated (stdGaussian E) _ C hC h T hTm (hT.trans (linearObservation_marginal μ x t hr hb hvar))

theorem pair (μ : Measure E) [IsProbabilityMeasure μ] (x : E) {r t θ : ℝ} (hr : 0<r)
    (hg : t^2+θ^2<1) (T : E×E→E×E) (hTm : Measurable T)
    (hT : ((stdGaussian E).prod (stdGaussian E)).map T=(pairObservationJoint μ x r t θ).fst) :
    MemLp T 2 ((stdGaussian E).prod (stdGaussian E)) := by
  obtain ⟨C,hC,h⟩ := cap μ x r (gainNorm t θ) (noiseScale t θ)
  exact dominated ((stdGaussian E).prod (stdGaussian E)) _ C hC (fun z=>h (backProjection t θ z)) T hTm
    (hT.trans (pairObservation_marginal μ x hr hg))
#print axioms scalar
#print axioms pair
end
end ColdStartV13.VisitFreshObservationMoments
