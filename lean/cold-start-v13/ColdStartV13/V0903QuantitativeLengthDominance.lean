import ColdStartV13.VisitLengthEnds
import ColdStartV13.ClockSurvivalTablePrice
import ColdStartV13.StandardAxiomAudit

/-! Compare the literal length and absolute-slope *measures* with survival
plus the paid compact tail. Integration against this dominance is valid for
arbitrary nonnegative payoffs, including source-selected energy bounds. -/
namespace ColdStartV13.V0903QuantitativeLengthDominance
open Real Set MeasureTheory
open VisitLengthDensity (law density density_measurable density_nonneg hi lo law_eq_density)
open VisitLengthOmega (timeWeight timeWeight_measurable timeWeight_nonneg)
open VisitLengthEnds (absSlope absSlope_measurable absSlope_nonneg cutoffConstant tailConstant pointwise_length_comparison)
open ClockSurvivalTablePrice (survivalMeasure)
open scoped ENNReal
noncomputable section
def base : Measure ℝ:=volume.restrict (Ioo 0 hi)
def slope : Measure ℝ:=base.withDensity (fun s=>ENNReal.ofReal (absSlope s))

theorem actual (d t:ℕ){L:ℝ}(hL:0≤L):
    law d t+slope≤ENNReal.ofReal (cutoffConstant L) • survivalMeasure d t+ENNReal.ofReal (tailConstant L) • base:=by
  let f:=fun s=>ENNReal.ofReal (density s)
  let g:=fun s=>ENNReal.ofReal (absSlope s)
  let w:=fun s=>ENNReal.ofReal (timeWeight d t s)
  let c:=ENNReal.ofReal (cutoffConstant L)
  let k:=ENNReal.ofReal (tailConstant L)
  have cf:0≤cutoffConstant L:=by unfold cutoffConstant;positivity
  have kf:0≤tailConstant L:=by unfold tailConstant;positivity
  have mf:Measurable f:=density_measurable.ennreal_ofReal
  have mw:Measurable w:=(timeWeight_measurable d t).ennreal_ofReal
  have lawf:law d t=base.withDensity f:=by
    have eq:(Ioo (0:ℝ) hi).indicator f=f:=by
      funext s
      by_cases hs:s∈Ioo (0:ℝ) hi
      · exact indicator_of_mem hs _
      · have hz:s∉Ioo lo hi:=fun h=>hs ⟨(by norm_num [lo] : (0:ℝ)<lo).trans h.1,h.2⟩
        simp only [indicator_of_notMem hs]
        simp [f,density,indicator_of_notMem hz]
    rw [law_eq_density,base,←withDensity_indicator measurableSet_Ioo,eq]
  have dom:(f+g)≤ᵐ[base] c • w+(fun _:ℝ=>k):=ae_of_all _ fun s=>by
    change ENNReal.ofReal (density s)+ENNReal.ofReal (absSlope s)≤
      ENNReal.ofReal (cutoffConstant L)*ENNReal.ofReal (timeWeight d t s)+ENNReal.ofReal (tailConstant L)
    rw [←ENNReal.ofReal_add (density_nonneg _) (absSlope_nonneg _),←ENNReal.ofReal_mul cf,
      ←ENNReal.ofReal_add (mul_nonneg cf (timeWeight_nonneg _ _ _)) kf]
    exact ENNReal.ofReal_le_ofReal (pointwise_length_comparison d t hL s)
  have z:=withDensity_mono dom
  rw [withDensity_add_left mf,withDensity_add_right _ measurable_const,withDensity_const,withDensity_smul c mw] at z
  exact lawf ▸ z

/-- The rough window cap is needed only on the true compact length
support; the payoff needs no measurable extension outside it. -/
theorem price (d t:ℕ){L:ℝ}(hL:0≤L)(F:ℝ→ℝ≥0∞)(B:ℝ≥0∞)
    (cap:∀r∈Ioo 0 hi,F r≤B):
    (∫⁻s,F s ∂law d t)+(∫⁻s,F s ∂slope)≤
      ENNReal.ofReal (cutoffConstant L)*(∫⁻s,F s ∂survivalMeasure d t)+
        ENNReal.ofReal (tailConstant L)*(B*ENNReal.ofReal hi):=by
  have s:∀ᵐr ∂base,r∈Ioo (0:ℝ) hi:=ae_restrict_mem measurableSet_Ioo
  have rough:(∫⁻r,F r ∂base)≤B*ENNReal.ofReal hi:=by
    apply (lintegral_mono_ae (s.mono cap)).trans
    rw [lintegral_const,base,Measure.restrict_apply_univ,Real.volume_Ioo]
    simp
  have z:=lintegral_mono' (actual d t hL) (le_refl F)
  simp only [lintegral_add_measure,lintegral_smul_measure,smul_eq_mul] at z
  exact z.trans (add_le_add le_rfl (mul_le_mul_right rough _))
end
end ColdStartV13.V0903QuantitativeLengthDominance
#assert_standard_axioms ColdStartV13.V0903QuantitativeLengthDominance.actual
#assert_standard_axioms ColdStartV13.V0903QuantitativeLengthDominance.price
