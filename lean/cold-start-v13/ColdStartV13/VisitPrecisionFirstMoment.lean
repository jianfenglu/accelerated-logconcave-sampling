import ColdStartV13.VisitBracketProbability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The truncated exponential precision has an absolute first moment
bound. Using its cap instead of its first moment would make the coefficient
of the manuscript's score correction depend on the accuracy parameter. -/
namespace ColdStartV13.VisitPrecisionFirstMoment
open MeasureTheory ProbabilityTheory Set Real Filter
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section

/-- Exact signed first-moment identity before normalization. -/
theorem centered (b : ℝ) :
    (∫ p in (10:ℝ)..b, exp (-p)*p) - 11*(∫ p in (10:ℝ)..b, exp (-p)) =
      (10-b)*exp (-b) := by
  let G := fun p : ℝ => (10-p)*exp (-p)
  have hd (p : ℝ) : HasDerivAt G (exp (-p)*p-11*exp (-p)) p := by
    have hp := ((hasDerivAt_id p).const_sub (10:ℝ)).mul ((hasDerivAt_id p).neg.exp)
    change HasDerivAt ((fun x : ℝ => 10 - id x) * fun x => exp ((-id) x))
      (exp (-p)*p - 11*exp (-p)) p
    convert hp using 1
    simp
    ring
  have h₁ : IntervalIntegrable (fun p : ℝ => exp (-p)*p) volume 10 b :=
    (by fun_prop : Continuous fun p : ℝ => exp (-p)*p).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun p : ℝ => exp (-p)) volume 10 b :=
    (by fun_prop : Continuous fun p : ℝ => exp (-p)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => hd p) (h₁.sub (h₂.const_mul 11))
  rw [intervalIntegral.integral_sub h₁ (h₂.const_mul 11), intervalIntegral.integral_const_mul] at h
  simpa [G] using h

/-- In the literal bracket law, the mean precision is at most 11,
uniformly over the truncation scale. -/
theorem bracket (L : ℝ) (hL : 1 ≤ L) : (∫ p, p ∂bracketMeasure L) ≤ 11 := by
  let b := endPoint L
  let f := fun p : ℝ => exp (-p) / normalization L
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf₀ (p : ℝ) : 0 ≤ f p := div_nonneg (exp_nonneg _) (normalization_pos hL).le
  have hb : 10 ≤ b := by dsimp [b,endPoint]; linarith
  have hread : (∫ p, p ∂bracketMeasure L) =
      (∫ p in (10:ℝ)..b, exp (-p)*p)/normalization L := by
    unfold bracketMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) (fun p => p)]
    simp only [ENNReal.toReal_ofReal (hf₀ _), smul_eq_mul]
    rw [← intervalIntegral.integral_of_le hb, ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro p _
    dsimp [f]
    ring
  rw [hread,div_le_iff₀ (normalization_pos hL)]
  have hd := centered b
  have hsign : (10-b)*exp (-b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (exp_nonneg _)
  change _ ≤ 11*(∫ p in (10:ℝ)..b, exp (-p))
  linarith only [hd,hsign]


/-- A pointwise O(p) score-energy price yields an absolute bracket
price, on the same conditional law used for the pair. -/
theorem joint_energy {Ω : Type*} [MeasurableSpace Ω]
    (L : ℝ) (hL : 1 ≤ L) (κ : Kernel ℝ Ω) [IsMarkovKernel κ]
    (F : ℝ × Ω → ℝ≥0∞) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hPoint : ∀ᵐ p ∂bracketMeasure L, (∫⁻ ω, F (p,ω) ∂κ p) ≤ ENNReal.ofReal (p*C)) :
    (∫⁻ w, F w ∂(bracketMeasure L ⊗ₘ κ)) ≤ ENNReal.ofReal (11*C) := by
  let : IsProbabilityMeasure (bracketMeasure L) :=
    VisitBracketProbability.bracket_probability hL
  have hs : ∀ᵐ p ∂bracketMeasure L, p ∈ Ioc (10:ℝ) (endPoint L) := by
    unfold bracketMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hi : Integrable (fun p : ℝ => p) (bracketMeasure L) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable (endPoint L) ?_
    filter_upwards [hs] with p hp
    simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith [hp.1] : 0 ≤ p)] using hp.2
  have hPos : 0 ≤ᵐ[bracketMeasure L] fun p => p*C := by
    filter_upwards [hs] with p hp
    exact mul_nonneg (by linarith [hp.1]) hC
  rw [Measure.lintegral_compProd hF]
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (p*C) ∂bracketMeasure L := lintegral_mono_ae hPoint
    _ = ENNReal.ofReal ((∫ p, p ∂bracketMeasure L)*C) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const C) hPos, integral_mul_const]
    _ ≤ ENNReal.ofReal (11*C) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (bracket L hL) hC)

end
end ColdStartV13.VisitPrecisionFirstMoment

#print axioms ColdStartV13.VisitPrecisionFirstMoment.centered
#print axioms ColdStartV13.VisitPrecisionFirstMoment.bracket
#print axioms ColdStartV13.VisitPrecisionFirstMoment.joint_energy
