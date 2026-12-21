import ColdStartV13.VisitKernelOUScoreMeasurability
import ColdStartV13.VisitRetainedOUTimeBudget

/-! The actual retained Gaussian derivative price; joint Borel
measurability and integrability on all fibres are discharged, not supplied
as extra likelihood-envelope hypotheses. -/
namespace ColdStartV13.VisitExactShiftedDerivativePrice
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitKernelOUScoreMeasurability ColdStartV13.VisitRetainedOUTimeBudget
open ColdStartV13.OUIntegratedMark ColdStartV13.VisitMomentumClock
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section

variable {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

def sourceEnergy (ν : Measure A) (κ : Kernel A E) (f : A × E → F)
    (c v p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, fibreEnergy κ f (ouPrecisionClock c v p) x ∂ν

theorem actual_source_energy_bound
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → F) (hfM : StronglyMeasurable f) (hf : MemLp f 2 (ν ⊗ₘ κ))
    {c a b v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hb : a≤b) (hbv : b<v) :
    Measurable (sourceEnergy ν κ f c v) ∧
      (∫⁻ p in Set.Icc a b, sourceEnergy ν κ f c v p) ≤
        ENNReal.ofReal (8*v^2)*ENNReal.ofReal (∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
  let g := integrableFibreMark κ f
  obtain ⟨hgM,hgi,hgF,hgEq⟩ := integrableFibreMark_spec ν κ f hfM (hf.integrable (by norm_num))
  have hg : MemLp g 2 (ν ⊗ₘ κ) := hf.ae_eq hgEq.symm
  have hMeas : Measurable (Function.uncurry (fibreEnergy κ g)) :=
    fibreEnergy_measurable_of_observed κ g (kernel_ouMark_hs_energy_measurable κ g hgM hgi)
  have ht : Measurable (ouPrecisionClock c v) := by
    unfold ouPrecisionClock ColdStartV13.VisitSparePrecisionSpeed.spareLogGain
      ColdStartV13.VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have hBorel : Measurable (sourceEnergy ν κ g c v) :=
    (hMeas.comp ((ht.comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  have hE : sourceEnergy ν κ g c v = sourceEnergy ν κ f c v := by
    funext p
    apply lintegral_congr_ae
    filter_upwards [hgF] with x hx
    unfold fibreEnergy
    rw [hx]
  have hnorm : (∫ q, ‖g q‖^2 ∂(ν ⊗ₘ κ)) = ∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ) :=
    integral_congr_ae (hgEq.mono fun _ h => congrArg (fun m : F => ‖m‖^2) h)
  have hB : (∫⁻ p in Set.Icc a b, sourceEnergy ν κ g c v p) ≤
      ENNReal.ofReal (8*v^2)*ENNReal.ofReal (∫ q, ‖g q‖^2 ∂(ν ⊗ₘ κ)) :=
    retained_source_precision_time_budget ν κ hgM hg hMeas hc₀ hc₁ ha hb hbv
  rw [hE,hnorm] at hB
  exact ⟨hE ▸ hBorel,hB⟩

theorem actual_selected_source_derivative_price
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → F) (hfM : StronglyMeasurable f) (hf : MemLp f 2 (ν ⊗ₘ κ))
    {c a b v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hb : a≤b) (hbv : b<v)
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχ01 : ∀ p,0≤χ p ∧ χ p≤1) :
    (∫ p in Set.Icc a b, χ p*((sourceEnergy ν κ f c v p).toReal/2)) ≤
      4*v^2*(∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
  let ζ : Measure ℝ := volume.restrict (Set.Icc a b)
  let H := sourceEnergy ν κ f c v
  obtain ⟨hH,hB⟩ := actual_source_energy_bound ν κ f hfM hf hc₀ hc₁ ha hb hbv
  have hbFinite : ENNReal.ofReal (8*v^2) * ENNReal.ofReal (∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hFin : (∫⁻ p, H p ∂ζ) ≠ ⊤ := ne_top_of_le_ne_top hbFinite hB
  have hHi : Integrable (fun p => (H p).toReal) ζ := integrable_toReal_of_lintegral_ne_top hH.aemeasurable hFin
  have hχi : Integrable (fun p => χ p*((H p).toReal/2)) ζ :=
    (hHi.div_const 2).mono' (hχ.mul (hH.ennreal_toReal.div_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        have h0 : 0≤(H p).toReal/2 := by positivity
        rw [Real.norm_of_nonneg (mul_nonneg (hχ01 p).1 h0)]
        exact mul_le_of_le_one_left h0 (hχ01 p).2)
  have hLe : (∫ p, (H p).toReal ∂ζ) ≤
      8*v^2*(∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
    have hF : 0 ≤ ∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ) := integral_nonneg fun q => sq_nonneg _
    have hQ := ENNReal.toReal_mono hbFinite hB
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hF] at hQ
    exact (integral_toReal hH.aemeasurable (ae_lt_top hH hFin)).trans_le hQ
  calc
    _ ≤ ∫ p, (H p).toReal/2 ∂ζ := integral_mono hχi (hHi.div_const 2) fun p =>
      mul_le_of_le_one_left (by positivity) (hχ01 p).2
    _ ≤ _ := by rw [integral_div]; linarith only [hLe]

end
end ColdStartV13.VisitExactShiftedDerivativePrice
