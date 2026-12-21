import ColdStartV13.GainCenterField
import ColdStartV13.GainMovingTest

/-!
# External-center derivative of a compact test of the actual gain law
-/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Metric Filter
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.ObservationDerivatives ColdStartV13.ForceMixing ColdStartV13.ForceContinuity
open scoped NNReal ENNReal Topology

open private ColdStartV13.ObservationDerivatives.densityValue_pos
  ColdStartV13.ObservationDerivatives.smoothedPotential_eq_log_value
  from ColdStartV13.ObservationDerivatives

namespace ColdStartV13.GainCenterLaw

noncomputable section

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace

section Generic

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [T2Space Z]

private local instance : NormedAddCommGroup (X→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (X→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace

/-- Differentiate a joint test with one fixed compact support in the
integrated variable. The derivative is dominated on a compact product. -/
theorem integral_hasFDerivAt_of_compact_support (μ : Measure Z) [IsFiniteMeasure μ]
    (T : X×Z → ℝ) (D : X×Z → X→L[ℝ]ℝ) (K : Set Z) (hK : IsCompact K)
    (hT : Continuous T) (hD : Continuous D)
    (hT₀ : ∀ x z, z ∉ K → T (x,z) = 0)
    (hD₀ : ∀ x z, z ∉ K → D (x,z) = 0)
    (hT' : ∀ x z, HasFDerivAt (fun y => T (y,z)) (D (x,z)) x) (x : X) :
    HasFDerivAt (fun y => ∫ z, T (y,z) ∂μ) (∫ z, D (x,z) ∂μ) x := by
  let S := closedBall x (1:ℝ)
  have hS : S ∈ 𝓝 x := closedBall_mem_nhds x one_pos
  let R := fun p : X×Z => ‖D p‖
  have hC : IsCompact (R '' (S ×ˢ K)) :=
    ((isCompact_closedBall x 1).prod hK).image hD.norm
  obtain ⟨C,hC⟩ := hC.bddAbove
  have hbound (z : Z) (y : X) (hy : y ∈ S) : ‖D (y,z)‖ ≤ max 0 C := by
    by_cases hz : z ∈ K
    · exact (hC (mem_image_of_mem R ⟨hy,hz⟩)).trans (le_max_right ..)
    · rw [hD₀ y z hz,norm_zero]
      exact le_max_left .. 
  have hTm (y : X) : AEStronglyMeasurable (fun z => T (y,z)) μ :=
    (hT.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.aestronglyMeasurable
  have hDx : AEStronglyMeasurable (fun z => D (x,z)) μ :=
    (hD.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.aestronglyMeasurable
  have hi : Integrable (fun z => T (x,z)) μ :=
    (hT.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK (hT₀ x))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=μ)
    (F:=fun y z => T (y,z)) (F':=fun y z => D (y,z)) (bound:=fun _ => max 0 C) hS
    (Filter.Eventually.of_forall hTm) hi hDx (Filter.Eventually.of_forall hbound)
    (integrable_const _) (Filter.Eventually.of_forall fun z y _ => hT' y z)

end Generic

section Actual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : NormedAddCommGroup (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 800000 in
/-- The derivative in the base center of an actual two-row observation test
expectation equals its exact log-density score paired with the test.
Compact support ensures no unproved derivative-moment bound is needed. -/
theorem pair_gain_expectation_hasFDerivAt {F : E→ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ≥0}
    (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    {r g₁ g₂ : ℝ} (hr : 0 < r) (hg : g₁^2+g₂^2 < 1) (x : E)
    (φ : E×E → ℝ) (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    let μ := gibbs F
    let ν := fun x => (pairObservationJoint μ x r g₁ g₂).fst
    let score := fun x z =>
      meanForce μ F r x-meanForce μ F (r*noiseScale g₁ g₂) (x+r • (g₁ • z.1 + g₂ • z.2))
    HasFDerivAt (fun x => ∫ z, φ z ∂ν x)
      (∫ z, φ z • (toDual ℝ E) (score x z) ∂ν x) x := by
  intro μ ν score
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let Γ := (stdGaussian E).prod (stdGaussian E)
  let s := r*noiseScale g₁ g₂
  let c := fun p : E×(E×E) => p.1+r • (g₁ • p.2.1+g₂ • p.2.2)
  let ℓ := fun p : E×(E×E) => (pairLikelihoodRatio μ p.1 r g₁ g₂ p.2).toReal
  have hns : 0 < noiseScale g₁ g₂ := Real.sqrt_pos.mpr (by unfold gainNorm; rw [Real.sq_sqrt (by positivity)]; linarith)
  have hs : 0 < s := mul_pos hr hns
  have hℓform (p : E×(E×E)) : ℓ p = densityValue μ s (c p) / densityValue μ r p.1 := by
    have he : pairLikelihoodRatio μ p.1 r g₁ g₂ p.2 =
        ENNReal.ofReal (densityValue μ s (c p) / densityValue μ r p.1) :=
      pairLikelihoodRatio_formula μ p.1 r g₁ g₂ p.2
    dsimp only [ℓ]
    rw [he,ENNReal.toReal_ofReal (div_nonneg
      (ColdStartV13.ObservationDerivatives.densityValue_pos μ hs (c p)).le
      (ColdStartV13.ObservationDerivatives.densityValue_pos μ hr p.1).le)]
  have hℓ₀ (p : E×(E×E)) : 0 < ℓ p := by
    rw [hℓform]
    exact div_pos (ColdStartV13.ObservationDerivatives.densityValue_pos μ hs (c p))
      (ColdStartV13.ObservationDerivatives.densityValue_pos μ hr p.1)
  have hℓexp (p : E×(E×E)) : ℓ p =
      Real.exp (smoothedPotential μ r p.1-smoothedPotential μ s (c p)) := by
    rw [ColdStartV13.ObservationDerivatives.smoothedPotential_eq_log_value μ hr,
      ColdStartV13.ObservationDerivatives.smoothedPotential_eq_log_value μ hs]
    rw [show -Real.log (densityValue μ r p.1) - -Real.log (densityValue μ s (c p)) =
      Real.log (densityValue μ s (c p)) - Real.log (densityValue μ r p.1) by ring]
    rw [← Real.log_div (ColdStartV13.ObservationDerivatives.densityValue_pos μ hs (c p)).ne'
      (ColdStartV13.ObservationDerivatives.densityValue_pos μ hr p.1).ne',
      Real.exp_log (div_pos (ColdStartV13.ObservationDerivatives.densityValue_pos μ hs (c p))
        (ColdStartV13.ObservationDerivatives.densityValue_pos μ hr p.1))]
    exact hℓform p
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hℓ : Continuous ℓ := by
    rw [show ℓ = _ from funext hℓexp]
    exact Real.continuous_exp.comp
      (((smoothedPotential_contDiff μ hr).continuous.comp continuous_fst).sub
      ((smoothedPotential_contDiff μ hs).continuous.comp hc))
  have hQ (u : ℝ) (hu : 0 < u) : Continuous (meanForce μ F u) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    let j : E → ℝ×E := fun z => (u,z)
    have hj : ContinuousAt j y := (continuous_const.prodMk continuous_id).continuousAt
    have h := meanForce_continuousAt_radius_center μ hL (j y) hu
    exact h.comp hj
  have hscore : Continuous (fun p : E×(E×E) => score p.1 p.2) :=
    ((hQ r hr).comp continuous_fst).sub ((hQ s hs).comp hc)
  let T := fun p : E×(E×E) => φ p.2*ℓ p
  let D := fun p : E×(E×E) => (φ p.2*ℓ p) • ((toDual ℝ E) (score p.1 p.2))
  have hT : Continuous T := (hφ.comp continuous_snd).mul hℓ
  have hD : Continuous D := hT.smul ((toDual ℝ E).continuous.comp hscore)
  have hT₀ (y : E) (z : E×E) (hz : z ∉ tsupport φ) : T (y,z) = 0 := by
    have hz' := image_eq_zero_of_notMem_tsupport hz
    simp [T,hz']
  have hD₀ (y : E) (z : E×E) (hz : z ∉ tsupport φ) : D (y,z) = 0 := by
    have hz' := image_eq_zero_of_notMem_tsupport hz
    simp [D,hz']
  have hder (y : E) (z : E×E) : HasFDerivAt (fun u => T (u,z)) (D (y,z)) y := by
    have h := (pair_gain_logDensity_hasGradientAt hF hL hZ hr hg y z).hasFDerivAt.exp
    change HasFDerivAt (fun u => Real.exp (Real.log (ℓ (u,z))))
      (Real.exp (Real.log (ℓ (y,z))) • (toDual ℝ E) (score y z)) y at h
    simp only [Real.exp_log (hℓ₀ _)] at h
    simpa only [T,D,smul_smul] using h.const_mul (φ z)
  have hd := integral_hasFDerivAt_of_compact_support Γ T D (tsupport φ) hφs hT hD hT₀ hD₀ hder x
  have hAe (y : E) : Measurable (pairLikelihoodRatio μ y r g₁ g₂) := by
    rewrite [show pairLikelihoodRatio μ y r g₁ g₂ =
      fun z => ENNReal.ofReal (ℓ (y,z)) from ?_]
    · exact ((hℓ.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal)
    · funext z
      dsimp [ℓ]
      rw [ENNReal.ofReal_toReal]
      simp [pairLikelihoodRatio_formula]
  have htop (y : E) : ∀ᵐ z ∂Γ, pairLikelihoodRatio μ y r g₁ g₂ z < ∞ :=
    Filter.Eventually.of_forall fun z => by rw [pairLikelihoodRatio_formula]; exact ENNReal.ofReal_lt_top
  have hν (y : E) : ν y = Γ.withDensity (pairLikelihoodRatio μ y r g₁ g₂) :=
    pairObservation_marginal μ y hr hg
  have hDmap : (∫ z, φ z • (toDual ℝ E) (score x z) ∂ν x) = ∫ z, D (x,z) ∂Γ := by
    rw [hν x,integral_withDensity_eq_integral_toReal_smul (hAe x) (htop x)]
    simp [D,ℓ,smul_smul,mul_comm]
  rw [hDmap]
  apply hd.congr_of_eventuallyEq
  filter_upwards with y
  rw [hν y,integral_withDensity_eq_integral_toReal_smul (hAe y) (htop y)]
  simp [T,ℓ,smul_eq_mul,mul_comm]

end Actual
end
end ColdStartV13.GainCenterLaw
