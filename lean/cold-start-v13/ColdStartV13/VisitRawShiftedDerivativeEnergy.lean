import ColdStartV13.VisitExactOUProjectionDerivative

namespace ColdStartV13.VisitRawShiftedDerivativeEnergy
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.GaussianHilbertSchmidt ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitKernelOUScoreMeasurability ColdStartV13.VisitExactShiftedDerivativePrice
open ColdStartV13.VisitRetainedOUTimeBudget
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section

variable {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

def rawDerivativeEnergy (κ : Kernel A E) (f : A×E → F) (c v : ℝ)
    (q : ℝ×(A×(E×E))) : ℝ :=
  hsSq (fderiv ℝ
    (ouMark (κ q.2.1) (fun y => integrableFibreMark κ f (q.2.1,y)) (ouPrecisionClock c v q.1))
    (observedPair (ouPrecisionClock c v q.1) q.2.2))

private theorem real_price_of_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Ω → ℝ)
    (hM : Measurable (fun q => ENNReal.ofReal (2*D q)))
    (hN : ∀ q, 0 ≤ D q) (v r : ℝ) (hr : 0 ≤ r)
    (hB : (∫⁻ q, ENNReal.ofReal (2*D q) ∂μ) ≤
      ENNReal.ofReal (8*v^2) * ENNReal.ofReal r) :
    Integrable D μ ∧ (∫ q, D q ∂μ) ≤ 4*v^2*r := by
  have h2 (q) : (ENNReal.ofReal (2*D q)).toReal = 2*D q :=
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (hN q))
  let B : ℝ≥0∞ := ENNReal.ofReal (8*v^2) * ENNReal.ofReal r
  have hBF : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hFin : (∫⁻ q, ENNReal.ofReal (2*D q) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hBF hB
  have hInt₂ : Integrable (fun q => 2*D q) (μ) := by
    simpa only [h2] using integrable_toReal_of_lintegral_ne_top hM.aemeasurable hFin
  have hInt : Integrable D (μ) := by
    convert hInt₂.div_const 2 using 1
    funext q
    ring
  have hBR : B.toReal = 8*v^2*r := by
    dsimp only [B]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hr]
  have hTo :
      (∫ q, (ENNReal.ofReal (2*D q)).toReal ∂μ) =
        (∫⁻ q, ENNReal.ofReal (2*D q) ∂μ).toReal :=
    integral_toReal hM.aemeasurable (ae_lt_top hM hFin)
  have hR : (∫ q, 2*D q ∂μ) ≤ 8*v^2*r := by
    simpa only [h2] using hTo.trans_le ((ENNReal.toReal_mono hBF hB).trans_eq hBR)
  refine ⟨hInt,?_⟩
  rw [integral_const_mul] at hR
  linarith only [hR]


omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem raw_fubini (ζ : Measure ℝ) [SigmaFinite ζ]
    (ν : Measure A) [IsProbabilityMeasure ν] (η : Kernel A (E × E))
    [IsMarkovKernel η] (D : ℝ × (A × (E × E)) → ℝ≥0∞) (hD : Measurable D) :
    (∫⁻ q, D q ∂ζ.prod (ν ⊗ₘ η)) =
      ∫⁻ p, ∫⁻ x, ∫⁻ z, D (p,(x,z)) ∂(η x) ∂ν ∂ζ := by
  rw [lintegral_prod D hD.aemeasurable]
  apply lintegral_congr
  intro p
  have hm : Measurable (fun z : A × (E × E) => D (p,z)) :=
    hD.comp (measurable_const.prodMk measurable_id)
  exact Measure.lintegral_compProd hm

set_option maxHeartbeats 400000 in
/-- Actual Hilbert--Schmidt lower derivative is integrable over the
single chronological realization, not just separate fixed-p slices.
This is the L² hypothesis used in the mixed-term Cauchy–Schwarz bound. -/
theorem raw_shifted_derivative_integrable
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → F) (hfM : StronglyMeasurable f) (hf : MemLp f 2 (ν ⊗ₘ κ))
    {c a b v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hb : a≤b) (hbv : b<v) :
    Integrable (rawDerivativeEnergy κ f c v)
      ((volume.restrict (Set.Icc a b)).prod
        (ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E)))) ∧
    (∫ q, rawDerivativeEnergy κ f c v q ∂((volume.restrict (Set.Icc a b)).prod
        (ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))))) ≤
      4*v^2*(∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
  let ζ : Measure ℝ := volume.restrict (Set.Icc a b)
  let μ : Measure (A × (E × E)) := ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))
  let D : ℝ × (A × (E × E)) → ℝ := rawDerivativeEnergy κ f c v
  let g : A × E → F := integrableFibreMark κ f
  change Integrable D (ζ.prod μ) ∧
    (∫ q, D q ∂(ζ.prod μ)) ≤ 4*v^2*(∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ))
  obtain ⟨hgM,hgi,hgF,hgEq⟩ := integrableFibreMark_spec ν κ f hfM (hf.integrable (by norm_num))
  have hLp : MemLp g 2 (ν ⊗ₘ κ) := hf.ae_eq hgEq.symm
  have ht : Measurable (ouPrecisionClock c v) := by
    unfold ouPrecisionClock ColdStartV13.VisitSparePrecisionSpeed.spareLogGain
      ColdStartV13.VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have hO : Measurable (fun q : ℝ×(A×(E×E)) => ((ouPrecisionClock c v q.1,q.2.1),q.2.2)) :=
    ((ht.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hMC := (kernel_ouMark_hs_energy_measurable κ g hgM hgi).comp hO
  have hM : Measurable (fun q => ENNReal.ofReal (2*D q)) := by
    simpa only [Function.comp_def, rawDerivativeEnergy, g, D] using hMC
  have hEq :
      (∫⁻ q, ENNReal.ofReal (2*D q) ∂ζ.prod μ) =
        ∫⁻ p, sourceEnergy ν κ g c v p ∂ζ := by
    let η : Kernel A (E × E) := κ.prod (Kernel.const A (stdGaussian E))
    have h₁ := raw_fubini ζ ν η (fun q => ENNReal.ofReal (2*D q)) hM
    refine h₁.trans ?_
    apply lintegral_congr
    intro p
    apply lintegral_congr
    intro x
    dsimp only [η]
    rw [Kernel.prod_apply, Kernel.const_apply]
    rfl
  have hNorm : (∫ q, ‖g q‖^2 ∂(ν ⊗ₘ κ)) = ∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ) :=
    integral_congr_ae (hgEq.mono fun _ h => congrArg (fun q : F => ‖q‖^2) h)
  let r : ℝ := ∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)
  let B : ℝ≥0∞ := ENNReal.ofReal (8*v^2) * ENNReal.ofReal r
  have hBG : (∫⁻ p, sourceEnergy ν κ g c v p ∂ζ) ≤
      ENNReal.ofReal (8*v^2) * ENNReal.ofReal (∫ q, ‖g q‖^2 ∂(ν ⊗ₘ κ)) :=
    (actual_source_energy_bound ν κ g hgM hLp hc₀ hc₁ ha hb hbv).2
  have hB : (∫⁻ q, ENNReal.ofReal (2*D q) ∂ζ.prod μ) ≤ B := by
    rw [hEq]
    simpa only [B, r, ← hNorm] using hBG
  exact real_price_of_lintegral (ζ.prod μ) D hM (fun q => hsSq_nonneg _) v r
    (integral_nonneg (fun q => sq_nonneg _)) hB

end
end ColdStartV13.VisitRawShiftedDerivativeEnergy
