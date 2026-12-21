import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0806BookSharpCaps
import ColdStartV13.V0808GainAvOfBounds
import ColdStartV13.VisitMixedBracketTail
import ColdStartV13.VisitCoefficientOmegaResidual
import ColdStartV13.VisitCoefficientNativeOmegaTonelli
import ColdStartV13.VisitTerminalRoughLagPolynomial

/-! No change of law for numerical reuse. A nonnegative pointwise
minorant of the already-paid stock square inherits its original Ω
bound and precision-window cap and hence the original sampled Av. -/
namespace ColdStartV13.V0808GainStockScoreAv
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitTerminalAllMarkOmega (charge budget)
open ColdStartV13.VisitTerminalNativeTail (Kex)
open scoped ENNReal
noncomputable section
variable {d : ℕ}

theorem signed_rough (C : Data d) :
    V0806BookSharpCaps.rough C.q⁻¹ ≤ ENNReal.ofReal (C.q⁻¹^660) := by
  let b := C.q⁻¹
  have hb₂ : 2≤b := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  have hb : 1≤b := (by norm_num : (1:ℝ)≤2).trans hb₂
  have h0 : 0≤b := zero_le_one.trans hb
  have hconst : (2:ℝ≥0∞)≤ENNReal.ofReal (b^567) := by
    have ht : b^1≤b^567 := pow_le_pow_right₀ hb (by norm_num)
    simpa only [ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal (hb₂.trans ((pow_one b).symm.le.trans ht))
  have hlow : ENNReal.ofReal (b^560)≤ENNReal.ofReal (b^567) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb (by norm_num))
  have h6 : (6:ℝ≥0∞)≤ENNReal.ofReal (b^3) := by
    have ht : (2:ℝ)^3≤b^3 := pow_le_pow_left₀ (by norm_num) hb₂ _
    simpa only [ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal ((by norm_num : (6:ℝ)≤2^3).trans ht)
  change ENNReal.ofReal (b^12)*(ENNReal.ofReal (b^567)+2+4*ENNReal.ofReal (b^560)) ≤ _
  calc
    _ ≤ ENNReal.ofReal (b^12)*
        (ENNReal.ofReal (b^567)+ENNReal.ofReal (b^567)+4*ENNReal.ofReal (b^567)) :=
      mul_le_mul' le_rfl (add_le_add (add_le_add le_rfl hconst) (mul_le_mul' le_rfl hlow))
    _ = ENNReal.ofReal (b^12)*(6*ENNReal.ofReal (b^567)) := by ring
    _ ≤ ENNReal.ofReal (b^12)*(ENNReal.ofReal (b^3)*ENNReal.ofReal (b^567)) :=
      mul_le_mul' le_rfl (mul_le_mul' h6 le_rfl)
    _ = ENNReal.ofReal (b^582) := by
      rw [←ENNReal.ofReal_mul (pow_nonneg h0 3),←ENNReal.ofReal_mul (pow_nonneg h0 12),
        ←pow_add,←pow_add]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb (by norm_num))

theorem output_rough (C : Data d) :
    ENNReal.ofReal (C.q⁻¹^579) ≤ ENNReal.ofReal (C.q⁻¹^660) :=
  ENNReal.ofReal_le_ofReal (pow_le_pow_right₀
    ((by norm_num : (1:ℝ)≤2).trans (VisitTerminalRoughLagPolynomial.qInv_ge_two C)) (by norm_num))

/-- The prices are evaluated directly under the two distinct original
length laws; neither precision measure nor payoff is changed. -/
def Both (C : Data d) (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) (I P : ℝ≥0∞) (V : ℝ→ℝ→ℝ≥0∞) : Prop :=
  let F := fun s=>∫⁻p,V s (max 10 p) ∂bracketMeasure C.L
  (∫⁻s,F s ∂survivalMeasure d step)≤P*ENNReal.ofReal C.a*budget C step Λ ν I ∧
  (∫⁻s,F s ∂law d step)≤
    (ENNReal.ofReal (cutoffConstant C.L)*P+V0808GainTailNumerics.coeff C)*
      ENNReal.ofReal C.a*budget C step Λ ν I

theorem from_stock (C : Data d) (step : ℕ) (Λ : Measure (Space d×Space d))
    [IsProbabilityMeasure Λ] (ν : Measure (Space d)) (I P R : ℝ≥0∞)
    (V N : ℝ→ℝ→ℝ≥0∞)
    (hV : ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→V s p≤N s p)
    (hΩ : (∫⁻s,∫⁻p,N s (max 10 p)∂bracketMeasure C.L ∂survivalMeasure d step)≤
      P*ENNReal.ofReal C.a*budget C step Λ ν I)
    (hN : ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤endPoint C.L+6→N s p≤R*(1+Kex Λ ν))
    (hR : R≤ENNReal.ofReal (C.q⁻¹^660)) : Both C step Λ ν I P V := by
  let F := fun s=>∫⁻p,V s (max 10 p) ∂bracketMeasure C.L
  have hPaid : (∫⁻s,F s ∂survivalMeasure d step)≤P*ENNReal.ofReal C.a*budget C step Λ ν I := by
    refine le_trans ?_ hΩ
    apply lintegral_mono_ae
    filter_upwards [VisitCoefficientNativeOmegaTonelli.survival_support d step] with s hs
    exact lintegral_mono (fun p=>hV s hs (max 10 p) (le_max_left _ _))
  have hTail : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),
      F s≤ENNReal.ofReal (C.q⁻¹^660)*(1+Kex Λ ν) := by
    have hVol : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Ioo (0:ℝ) hi :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hVol] with s hs
    have hLen : s∈Icc (0:ℝ) (1/16) := ⟨hs.1.le,hs.2.le⟩
    let _ : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
      VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
    calc
      F s ≤ ∫⁻ _ : ℝ,R*(1+Kex Λ ν) ∂bracketMeasure C.L := by
        apply lintegral_mono_ae
        filter_upwards [VisitCoefficientOmegaResidual.supportP C] with p hp
        rw [max_eq_right hp.1.le]
        exact (hV s hLen p hp.1.le).trans (hN s hLen p hp.1.le (by linarith [hp.2]))
      _ = R*(1+Kex Λ ν) := by rw [lintegral_const,measure_univ,mul_one]
      _ ≤ _ := mul_le_mul' hR le_rfl
  exact ⟨hPaid,V0808GainAvOfBounds.actual C step Λ ν I P F hPaid hTail⟩

#assert_standard_axioms ColdStartV13.V0808GainStockScoreAv.signed_rough
#assert_standard_axioms ColdStartV13.V0808GainStockScoreAv.output_rough
#assert_standard_axioms ColdStartV13.V0808GainStockScoreAv.from_stock
end
end ColdStartV13.V0808GainStockScoreAv
