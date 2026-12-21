import ColdStartV13.VisitRetainedKernelLaw
import ColdStartV13.VisitHardCorrectionWindow
import ColdStartV13.VisitSignedHardIdentity

namespace ColdStartV13.VisitHardSignedPrice
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget ColdStartV13.VisitDerivativeBump ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitRetainedKernelLaw
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

theorem sign_weight_le (a : ℝ) (χ : ℝ→ℝ) (hχ : ∀ p, χ p≤1) :
    bumpLaw a χ ≤ (volume : Measure ℝ).restrict (Icc a (a+1)) := by
  let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
  calc
    _ ≤ ζ.withDensity (fun _ => (1:ℝ≥0∞)) := withDensity_mono (ae_of_all _ (fun p =>
      (ENNReal.ofReal_le_ofReal (hχ p)).trans_eq ENNReal.ofReal_one))
    _ = _ := by simp [ζ]

set_option maxHeartbeats 350000 in
/-- Exact lower law, same Gaussian read and unnormalized sign selection as
the signed hard identity, not a surrogate joint window. -/
theorem selected_actual_correction (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X)
    [IsMarkovKernel κ] (c a v : ℝ) (χ : ℝ→ℝ) (hχ : ∀ p, χ p≤1) (ρ : ℝ→X→Measure X)
    (hLo : ∀ p∈Icc a (a+1), ∀ x, ρ p x = ((κ x).prod Γ).map (observedPair (ouPrecisionClock c v p)))
    (P : ℝ×S→ℝ) (hM : Measurable P) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let π₀ := ζ.prod ν
    let low := fun p => retainedLower (ν ⊗ₘ κ) (ouPrecisionClock c v p)
    let E := fun p => ∫ z, P (p,z) ∂low p
    let B := fun s : ℝ×X => ∫ o, |P (s.1,(s.2,o))| ∂ρ s.1 s.2
    (∀ᵐ p ∂ζ, ∀ᵐ x ∂ν, Integrable (fun o => P (p,(x,o))) (ρ p x)) →
    Integrable B π₀ →
    Integrable E (bumpLaw a χ) ∧ |∫ p, E p ∂bumpLaw a χ| ≤ ∫ s, B s ∂π₀ := by
  intro ζ π₀ low E B hI hB
  let b := fun p => ∫ x, B (p,x) ∂ν
  have hb : Integrable b ζ := hB.integral_prod_left
  have hnn (p : ℝ) : 0≤b p := integral_nonneg fun x => integral_nonneg fun o => abs_nonneg _
  have hM' : Measurable (fun s : ℝ×(S×X) => P (s.1,retainedRead (ouPrecisionClock c v s.1) s.2)) := by
    have ht : Measurable (ouPrecisionClock c v) := by
      unfold ouPrecisionClock VisitSparePrecisionSpeed.spareLogGain VisitSparePrecisionSpeed.spareVariance
      fun_prop
    apply hM.comp
    unfold retainedRead observedPair OUIntegratedMark.clock
    fun_prop
  have hEM : AEStronglyMeasurable E ζ := by
    have he (p : ℝ) : E p = ∫ z : S×X, P (p,retainedRead (ouPrecisionClock c v p) z)
      ∂(ν ⊗ₘ κ).prod Γ :=
      integral_map (retainedRead_fixed_measurable _).aemeasurable
        ((hM.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable)
    simp_rw [show E = _ from funext he]
    exact hM'.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have he : ∀ᵐ p ∂ζ, |E p| ≤ b p := by
    filter_upwards [hI,hB.prod_right_ae,ae_restrict_mem measurableSet_Icc] with p hI hBI hp
    let K := lowerMomentumKernel κ (ouPrecisionClock c v p)
    have hK (x : X) : K x = ρ p x := (lowerMomentumKernel_apply κ _ x).trans (hLo p hp x).symm
    let : IsMarkovKernel K := by
      unfold K lowerMomentumKernel
      apply Kernel.IsMarkovKernel.map
      unfold observedPair
      fun_prop
    have hP : Measurable (fun z : S => P (p,z)) := hM.comp (measurable_const.prodMk measurable_id)
    have hf : Integrable (fun z : S => P (p,z)) (ν ⊗ₘ K) := by
      apply (Measure.integrable_compProd_iff hP.aestronglyMeasurable).2
      simp_rw [hK, Real.norm_eq_abs]
      exact ⟨hI,hBI⟩
    change |∫ z, P (p,z) ∂retainedLower (ν ⊗ₘ κ) _| ≤ _
    rw [retained_lower_measure_disintegration]
    apply abs_integral_le_integral_abs.trans
    rw [Measure.integral_compProd hf.abs]
    simp_rw [hK]
    exact le_rfl
  have hζI : Integrable E ζ := hb.mono' hEM he
  have hle := sign_weight_le a χ hχ
  refine ⟨hζI.mono_measure hle,?_⟩
  calc
    _ ≤ ∫ p, |E p| ∂bumpLaw a χ := abs_integral_le_integral_abs
    _ ≤ ∫ p, |E p| ∂ζ := integral_mono_measure hle (ae_of_all _ (fun p => abs_nonneg _)) hζI.abs
    _ ≤ ∫ p, b p ∂ζ := integral_mono_ae hζI.abs hb he
    _ = _ := (integral_prod _ hB).symm

end
end ColdStartV13.VisitHardSignedPrice
#print axioms ColdStartV13.VisitHardSignedPrice.selected_actual_correction
