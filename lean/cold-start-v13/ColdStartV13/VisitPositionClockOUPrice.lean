import ColdStartV13.VisitRetainedOUTimeBudget
import ColdStartV13.VisitPositionBesselMark
import ColdStartV13.VisitPositionMixedScore
import ColdStartV13.VisitRetainedKernelLaw

/-! The final selected OU-window derivative price in Appendix B.
The exact retained Markov-fibre law and its statistics are used. -/
namespace ColdStartV13.VisitPositionClockOUPrice
open MeasureTheory ProbabilityTheory Set Filter Real
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitRetainedOUTimeBudget
open scoped ENNReal
noncomputable section

variable {A E F : Type*} [MeasurableSpace A]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]

def precisionEnergy (ν : Measure A) (κ : Kernel A E) (f : A×E → F) (c v p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, fibreEnergy κ f (ouPrecisionClock c v p) x ∂ν

theorem selected_position_OU_price
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → F) (hfM : StronglyMeasurable f) (hf : MemLp f 2 (ν ⊗ₘ κ))
    (hMeas : Measurable (Function.uncurry (fibreEnergy κ f)))
    {c a b v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hb : a≤b) (hbv : b<v)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχ01 : ∀ p,0≤χ p ∧ χ p≤1) :
    (∫ p in Icc a b, χ p*((precisionEnergy ν κ f c v p).toReal/2)) ≤
      4*v^2*(∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
  let ζ : Measure ℝ := volume.restrict (Icc a b)
  let H := precisionEnergy ν κ f c v
  have ht : Measurable (ouPrecisionClock c v) := by
    unfold ouPrecisionClock ColdStartV13.VisitSparePrecisionSpeed.spareLogGain
    unfold ColdStartV13.VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have hH : Measurable H := by
    exact ((hMeas.comp ((ht.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  have hB : (∫⁻ p, H p ∂ζ) ≤ ENNReal.ofReal (8*v^2) *
      ENNReal.ofReal (∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) :=
    retained_source_precision_time_budget ν κ hfM hf hMeas hc₀ hc₁ ha hb hbv
  have hbFinite : ENNReal.ofReal (8*v^2) * ENNReal.ofReal (∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hFin : (∫⁻ p, H p ∂ζ) ≠ ⊤ := ne_top_of_le_ne_top hbFinite hB
  have hHi : Integrable (fun p => (H p).toReal) ζ := integrable_toReal_of_lintegral_ne_top hH.aemeasurable hFin
  have hχi : Integrable (fun p => χ p*((H p).toReal/2)) ζ :=
    (hHi.div_const 2).mono' (hχ.mul (hH.ennreal_toReal.div_const 2)).aestronglyMeasurable
      (ae_of_all _ fun p => by
        have h0 : 0≤(H p).toReal/2 := by positivity
        rw [Real.norm_of_nonneg (mul_nonneg (hχ01 p).1 h0)]
        exact mul_le_of_le_one_left h0 (hχ01 p).2)
  have hLe : (∫ p, (H p).toReal ∂ζ) ≤
      8*v^2*(∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
    have hF : 0 ≤ ∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ) := integral_nonneg fun q => sq_nonneg _
    have h' := ENNReal.toReal_mono hbFinite hB
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hF] at h'
    exact (integral_toReal hH.aemeasurable
      (ae_lt_top hH hFin)).trans_le h'
  calc
    _ ≤ ∫ p, (H p).toReal/2 ∂ζ := integral_mono hχi (hHi.div_const 2) fun p =>
      mul_le_of_le_one_left (by positivity) (hχ01 p).2
    _ ≤ _ := by rw [integral_div]; linarith only [hLe]

section ActualMixed
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUIntegratedMark (ouMark)
open ColdStartV13.OUGradientBudget (observedPair)
open ColdStartV13.VisitRetainedOUProjection (retainedLower)
open ColdStartV13.VisitRetainedKernelLaw (retained_lower_measure_disintegration lowerMomentumKernel lowerMomentumKernel_apply)
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitPositionBesselMark (posDeriv)

variable {I : Type*} [Fintype I]
local notation "S" => (V I×V I)
local notation "Γ" => (stdGaussian (V I))

def mixedEnergy (K : S → ℝ) (y : S) : ℝ :=
  ∑ i, ‖posDeriv (momScore K) y i‖^2

private theorem mixedEnergy_nonneg (K : S → ℝ) (y : S) : 0 ≤ mixedEnergy K y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem mixedEnergy_continuous (K : S → ℝ) (hK : ContDiff ℝ 2 K) : Continuous (mixedEnergy K) :=
  continuous_finsetSum _ fun i _ =>
    (((ContinuousLinearMap.apply ℝ (V I) (ColdStartV13.VisitPositionBesselMark.posDir i)).continuous.comp
      ((momScore_smooth K hK).continuous_fderiv one_ne_zero)).norm.pow 2)

set_option maxHeartbeats 320000 in
/-- Exact real/extended-valued identification of the physical mixed Hessian
energy and the retained vector OU derivative budget at one precision. -/
theorem retained_fibre_mixed_energy (ν : Measure (V I)) [IsProbabilityMeasure ν]
    (κ : Kernel (V I) (V I)) [IsMarkovKernel κ] (f : S → V I) (t : ℝ)
    (K : S → ℝ) (hK : ContDiff ℝ 2 K)
    (hProj : ∀ x o, posScore K (x,o) = ouMark (κ x) (fun z => f (x,z)) t o)
    (hI : Integrable (mixedEnergy K) (retainedLower (ν ⊗ₘ κ) t)) :
    (∫⁻ x, fibreEnergy κ f t x ∂ν) =
      ENNReal.ofReal (2*(∫ y, mixedEnergy K y ∂retainedLower (ν ⊗ₘ κ) t)) := by
  let H := fun y => ENNReal.ofReal (2*mixedEnergy K y)
  have hH : Measurable H := (continuous_const.mul (mixedEnergy_continuous K hK)).measurable.ennreal_ofReal
  have hY : Measurable (observedPair (E:=V I) t) := by unfold observedPair; fun_prop
  calc
    _ = ∫⁻ x, ∫⁻ z : V I×V I, H (x,observedPair t z) ∂((κ x).prod Γ) ∂ν := by
      apply lintegral_congr
      intro x
      apply lintegral_congr
      intro z
      have hF : (fun o => posScore K (x,o)) = ouMark (κ x) (fun z => f (x,z)) t :=
        funext fun o => hProj x o
      have hh := mixed_score_hs_exact K hK (x,observedPair t z)
      rw [hF] at hh
      exact congrArg (fun d : ℝ => ENNReal.ofReal (2*d)) hh.symm
    _ = ∫⁻ x, ∫⁻ o, H (x,o) ∂lowerMomentumKernel κ t x ∂ν := by
      apply lintegral_congr
      intro x
      rw [lowerMomentumKernel_apply]
      have hHX : Measurable (fun o => H (x,o)) :=
        hH.comp (measurable_const.prodMk measurable_id)
      exact (lintegral_map hHX hY).symm
    _ = ∫⁻ y, H y ∂retainedLower (ν ⊗ₘ κ) t := by
      have hl (x : V I) : IsProbabilityMeasure (lowerMomentumKernel κ t x) := by
        rw [lowerMomentumKernel_apply]
        exact (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
      let _ : IsMarkovKernel (lowerMomentumKernel κ t) := ⟨hl⟩
      rw [retained_lower_measure_disintegration,Measure.lintegral_compProd hH]
    _ = _ := by
      rw [←ofReal_integral_eq_lintegral_ofReal (hI.const_mul 2) (ae_of_all _ fun y =>
        mul_nonneg (by norm_num) (mixedEnergy_nonneg K y)),integral_const_mul]

/-- The actual mixed-slot derivative price with the literal source sign
selection. The lower-position mark is the canonical vector OU projection. -/
theorem selected_mixed_position_OU_price (ν : Measure (V I)) [IsProbabilityMeasure ν]
    (κ : Kernel (V I) (V I)) [IsMarkovKernel κ]
    (f : S → V I) (hfM : StronglyMeasurable f) (hf : MemLp f 2 (ν ⊗ₘ κ))
    (hMeas : Measurable (Function.uncurry (fibreEnergy κ f)))
    {c a b v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hb : a≤b) (hbv : b<v)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχ01 : ∀ p,0≤χ p ∧ χ p≤1)
    (K : ℝ → S → ℝ)
    (hK : ∀ᵐ p ∂(volume.restrict (Icc a b)), ContDiff ℝ 2 (K p))
    (hProj : ∀ᵐ p ∂(volume.restrict (Icc a b)), ∀ x o,
      posScore (K p) (x,o) = ouMark (κ x) (fun z => f (x,z)) (ouPrecisionClock c v p) o)
    (hI : ∀ᵐ p ∂(volume.restrict (Icc a b)), Integrable (mixedEnergy (K p))
      (retainedLower (ν ⊗ₘ κ) (ouPrecisionClock c v p))) :
    (∫ p in Icc a b, χ p*(∫ o, mixedEnergy (K p) o
      ∂retainedLower (ν ⊗ₘ κ) (ouPrecisionClock c v p))) ≤ 4*v^2*(∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
  have hh := selected_position_OU_price ν κ f hfM hf hMeas hc₀ hc₁ ha hb hbv χ hχ hχ01
  refine le_trans (le_of_eq ?_) hh
  apply integral_congr_ae
  filter_upwards [hK,hProj,hI] with p hKs hPs hIs
  have h := retained_fibre_mixed_energy ν κ f (ouPrecisionClock c v p) (K p) hKs hPs hIs
  have h0 : 0≤2*(∫ o, mixedEnergy (K p) o ∂retainedLower (ν ⊗ₘ κ) (ouPrecisionClock c v p)) :=
    mul_nonneg (by norm_num) (integral_nonneg (mixedEnergy_nonneg (K p)))
  rw [precisionEnergy,h,ENNReal.toReal_ofReal h0]
  ring

end ActualMixed

end
end ColdStartV13.VisitPositionClockOUPrice
