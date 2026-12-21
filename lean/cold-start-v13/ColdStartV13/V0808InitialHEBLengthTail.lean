import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ClockSurvivalTablePrice
import ColdStartV13.VisitLengthEnds

/-! Nonnegative comparison of the actual sampled length measure against
its survival measure, with the exact density-tail coefficient. This
variant allows extended nonnegative inner precision and tape costs;
no pointwise assumption is made on the already integrated Ω budget. -/
namespace ColdStartV13.V0808InitialHEBLengthTail
open Set MeasureTheory
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitLengthOmega ColdStartV13.VisitLengthEnds
open ColdStartV13.ClockSurvivalTablePrice
open scoped ENNReal
noncomputable section

theorem actual (d step:ℕ) {L:ℝ} (hL:0≤L) (F:ℝ→ℝ≥0∞) (hF:Measurable F)
    (B:ℝ≥0∞) (hB:∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),F s≤B):
    (∫⁻s,F s ∂law d step)≤
      ENNReal.ofReal (cutoffConstant L)*(∫⁻s,F s ∂survivalMeasure d step)+
        ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant L)*B) :=by
  let ρ:=volume.restrict (Ioo (0:ℝ) hi)
  let K:=ENNReal.ofReal (cutoffConstant L)
  let T:=ENNReal.ofReal (tailConstant L)
  let D:=fun s=>ENNReal.ofReal (density s)*F s
  let W:=fun s=>ENNReal.ofReal (timeWeight d step s)*F s
  have hD:(∫⁻s,F s ∂law d step)=∫⁻s,D s ∂ρ:=by
    rw [law_eq_density,lintegral_withDensity_eq_lintegral_mul _ density_measurable.ennreal_ofReal hF]
    change (∫⁻s,D s)=(∫⁻s,D s ∂ρ)
    rw [←lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro s
    by_cases h:s∈Ioo (0:ℝ) hi
    · simp [h]
    · have h':s∉Ioo lo hi:=fun hh=>h ⟨(by norm_num [lo] : (0:ℝ) < lo).trans hh.1,hh.2⟩
      simp [h,h',D,density]
  have hW:(∫⁻s,F s ∂survivalMeasure d step)=∫⁻s,W s ∂ρ:=by
    unfold survivalMeasure
    exact lintegral_withDensity_eq_lintegral_mul _ (timeWeight_measurable d step).ennreal_ofReal hF
  have hK:0≤cutoffConstant L:=by unfold cutoffConstant;positivity
  have hT:0≤tailConstant L:=by unfold tailConstant;positivity
  have hpt(s):ENNReal.ofReal (density s)≤K*ENNReal.ofReal (timeWeight d step s)+T:=by
    dsimp [K,T]
    rw [←ENNReal.ofReal_mul hK,←ENNReal.ofReal_add (mul_nonneg hK (timeWeight_nonneg d step s)) hT]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right (absSlope_nonneg s)).trans
      (pointwise_length_comparison d step hL s))
  have hρ:ρ univ=ENNReal.ofReal hi:=by
    rw [Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]
  rw [hD,hW]
  calc
    _≤∫⁻s,K*W s+T*B ∂ρ:=by
      apply lintegral_mono_ae
      filter_upwards [hB] with s hs
      have hs':D s≤(K*ENNReal.ofReal (timeWeight d step s)+T)*F s:=
        mul_le_mul' (hpt s) (le_refl _)
      refine hs'.trans ?_
      rw [add_mul,mul_assoc]
      exact add_le_add le_rfl (mul_le_mul' (le_refl T) hs)
    _ = _ :=by
      rw [lintegral_add_right (μ:=ρ) (fun s=>K*W s) measurable_const,
        lintegral_const_mul' _ _ (show K≠⊤ from ENNReal.ofReal_ne_top),lintegral_const,hρ]
      exact congrArg (fun r=>K*(∫⁻s,W s ∂ρ)+r) (mul_comm _ _)

end
end ColdStartV13.V0808InitialHEBLengthTail
#print axioms ColdStartV13.V0808InitialHEBLengthTail.actual

#assert_standard_axioms ColdStartV13.V0808InitialHEBLengthTail.actual
#print axioms ColdStartV13.V0808InitialHEBLengthTail.actual
