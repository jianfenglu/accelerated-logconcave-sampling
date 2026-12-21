import ColdStartV13.VisitTerminalCappedBracket
namespace ColdStartV13.VisitTerminalEndpointPrecisionTonelli
open Set Filter Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open scoped ENNReal MeasureTheory
noncomputable section
set_option maxHeartbeats 820000

/-- Final h integration for the one noisy row on the original precision
law. The absolute is after the entire signed scalar variation, and the
domain is exactly 0<h<1/p. Nonnegative Tonelli, not an unsigned mixed
moment hypothesis, provides the integrability used at the endpoint. -/
theorem actual (L:ℝ)(hL:1≤L)(A:ℝ→ℝ)(D:ℝ×ℝ→ℝ)(mD:Measurable D)
    {B:ℝ}(hB:0≤B):
    let precLaw:=bracketMeasure L
    let Q:=fun h p:ℝ=>if h<1/p then |D (h,p)| else 0
    (∀p∈Ioc (10:ℝ) (endPoint L),A p=∫h in Ioo 0 (1/p), D (h,p)) →
    (∀h∈Ioc (0:ℝ) (1/10), Integrable (Q h) precLaw ∧ (∫p,Q h p ∂precLaw)≤B) →
    Integrable A precLaw ∧ (∫p,|A p| ∂precLaw)≤B/10:=by
  intro precLaw Q hA hQ
  let I:=Ioc (0:ℝ) (1/10)
  let ν:Measure ℝ:=volume.restrict I
  let Z:=fun z:ℝ×ℝ=>ENNReal.ofReal (Q z.1 z.2)
  have mAbs:Measurable (fun hp:ℝ×ℝ=>|D hp|):=continuous_abs.measurable.comp mD
  have mQ:Measurable (Function.uncurry Q):=mAbs.piecewise
    (measurableSet_lt measurable_fst (measurable_const.div measurable_snd)) measurable_const
  have mZ:Measurable Z:=mQ.ennreal_ofReal
  let _:IsProbabilityMeasure precLaw:=VisitMixedBracketTail.bracket_probability hL
  have hn:∀h p:ℝ,0≤Q h p:=fun h p=>by unfold Q;split <;> positivity
  have hν:ν Set.univ=ENNReal.ofReal (1/10:ℝ):=by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,sub_zero]
  have hCap:(∫⁻z,Z z ∂ν.prod precLaw)≤ENNReal.ofReal (B/10):=by
    rw [lintegral_prod _ mZ.aemeasurable]
    calc
      _ ≤ ∫⁻h,ENNReal.ofReal B ∂ν:=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (s:=I) measurableSet_Ioc] with h hh
        obtain ⟨i,b⟩:=hQ h hh
        change (∫⁻p,ENNReal.ofReal (Q h p) ∂precLaw)≤_
        rw [←ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ (hn h))]
        exact ENNReal.ofReal_le_ofReal b
      _ = _:=by
        rw [lintegral_const,hν,←ENNReal.ofReal_mul hB]
        congr 1
        ring
  have hprecLaw:∀ᵐ p∂precLaw,p∈Ioc (10:ℝ) (endPoint L):=by
    have hc:precLaw ≪ (volume:Measure ℝ).restrict (Ioc (10:ℝ) (endPoint L)):=by
      unfold precLaw bracketMeasure
      exact withDensity_absolutelyContinuous _ _
    exact hc.ae_le (ae_restrict_mem measurableSet_Ioc)
  let G:=fun p:ℝ=>∫h in Ioo 0 (1/p),D (h,p)
  have mG:Measurable G:=by
    have ell:Measurable (fun z:ℝ×ℝ=>if z.2∈Ioo (0:ℝ) (1/z.1) then D (z.2,z.1) else 0):=by
      refine (mD.comp measurable_swap).piecewise ?_ measurable_const
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_const.div measurable_fst))
    have eq (p:ℝ):G p=∫h,(if h∈Ioo (0:ℝ) (1/p) then D (h,p) else 0):=by
      calc
        _ = ∫h,(Ioo (0:ℝ) (1/p)).indicator (fun h=>D (h,p)) h:=
          (integral_indicator (μ:=(volume:Measure ℝ)) (f:=fun h=>D (h,p)) measurableSet_Ioo).symm
        _ = _:=by
          refine integral_congr_ae (ae_of_all _ (fun h=>?_))
          change (Ioo (0:ℝ) (1/p)).indicator (fun h=>D (h,p)) h=
            (if h∈Ioo (0:ℝ) (1/p) then D (h,p) else 0)
          by_cases hh:h∈Ioo (0:ℝ) (1/p)
          · rw [indicator_of_mem hh,ite_eq_left hh]
          · rw [indicator_of_notMem hh,ite_eq_right hh]
    rw [funext eq]
    exact ell.stronglyMeasurable.integral_prod_right'.measurable
  have eG:A=ᵐ[precLaw] G:=hprecLaw.mono fun p hp=>hA p hp
  have hAbs:∀ᵐ p∂precLaw,ENNReal.ofReal |A p|≤∫⁻h,Z (h,p) ∂ν:=by
    filter_upwards [hprecLaw] with p hp
    have hp₀:0<p:=by linarith [hp.1]
    have hI:Ioo (0:ℝ) (1/p)⊆I:=by
      intro h hh
      exact ⟨hh.1,hh.2.le.trans (one_div_le_one_div_of_le (by norm_num) hp.1.le)⟩
    have eq₁:(∫⁻h,Z (h,p) ∂ν)=∫⁻h in Ioo (0:ℝ) (1/p),‖D (h,p)‖ₑ:=by
      rw [←Measure.restrict_restrict_of_subset hI]
      rw [←lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (s:=I) measurableSet_Ioc] with h hh
      change ENNReal.ofReal (if h<1/p then |D (h,p)| else 0)=
        (Ioo (0:ℝ) (1/p)).indicator (fun h=>‖D (h,p)‖ₑ) h
      by_cases ht:h<1/p
      · have hmem:h∈Ioo (0:ℝ) (1/p):=⟨hh.1,ht⟩
        rw [ite_eq_left ht,indicator_of_mem hmem,←Real.norm_eq_abs,ofReal_norm]
      · have hmem:h∉Ioo (0:ℝ) (1/p):=fun j=>ht j.2
        rw [ite_eq_right ht,indicator_of_notMem hmem,ENNReal.ofReal_zero]
    rw [hA p hp,eq₁,←Real.norm_eq_abs,ofReal_norm]
    exact enorm_integral_le_lintegral_enorm _
  have hJ:(∫⁻p,ENNReal.ofReal |A p| ∂precLaw)≤ENNReal.ofReal (B/10):=
    (lintegral_mono_ae hAbs).trans (by rw [←lintegral_prod_symm _ mZ.aemeasurable];exact hCap)
  have hi:Integrable A precLaw:=⟨mG.aestronglyMeasurable.congr eG.symm,by
    change (∫⁻p,‖A p‖ₑ ∂precLaw)<⊤
    simpa only [←ofReal_norm,Real.norm_eq_abs] using hJ.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi,?_⟩
  have hS:0≤∫p,|A p| ∂precLaw:=integral_nonneg fun p=>abs_nonneg _
  rw [←ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _=>abs_nonneg _)] at hJ
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hJ
end
end ColdStartV13.VisitTerminalEndpointPrecisionTonelli
#print axioms ColdStartV13.VisitTerminalEndpointPrecisionTonelli.actual
