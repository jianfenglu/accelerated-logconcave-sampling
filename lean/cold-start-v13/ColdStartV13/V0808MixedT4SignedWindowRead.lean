import ColdStartV13.V0808MixedT4SignedWindowAbsolute

/-! The measurable original scalar is identified on the full legal
precision window, using the exact native read and its Gaussian tape.
This is independent of any H/Q estimate. -/
namespace ColdStartV13.V0808MixedT4SignedWindowRead
open Set Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitSparePrecisionSpeed (spareVariance spare_variance_bounds)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained)
open ColdStartV13.V0808MixedT4RawScalarTape (High lowerWindow originalHigh originalTape)
open ColdStartV13.V0808MixedT4SignedGlobalFubini (lowerDerivative)
open ColdStartV13.V0808MixedT4SignedActualRead (tapeRead preservation)
open ColdStartV13.V0808MixedT4SignedTapeBorel (diffCore cores probe probe_measurable agreement)
open ColdStartV13.V0808MixedT4SignedTapeL1 (original_moment low_carrier)
open ColdStartV13.V0808MixedT4SignedWindowAbsolute (rate)
open private on_tape from ColdStartV13.V0808MixedT4SignedTapeL1
noncomputable section
variable {d : ℕ}

theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v) :
    ∃ s : ℝ→ℝ,Measurable s ∧ Integrable s (lowerWindow a) ∧
      ∀ p∈Icc a (a+1),s p=rate D E t p := by
  let μ := originalHigh D rv
  let γ := stdGaussian (Space d)
  let ρ := lowerWindow a
  let : IsProbabilityMeasure (retained D E) := rv.retainedProb
  let : IsMarkovKernel (K D rv) := rv.unitSpareMarkov
  let : IsProbabilityMeasure μ := by unfold μ originalHigh; infer_instance
  let : IsFiniteMeasure ρ := by unfold ρ lowerWindow; infer_instance
  let F := diffCore D E t ∘ probe D v
  let S := fun p=>∫ z : High D×Space d,F (p,z) ∂μ.prod γ
  let V := spareVariance D.retainedMass
  have mV : Measurable V := (measurable_id.div (measurable_const.add measurable_id)).sub_const _
  have hv₀ : 10≤v := by linarith only [ha,hv.1]
  have hMom := original_moment D hξ hpaths ht hv₀ he rv
  have hD := (cores D hξ hpaths ht he hE hEi).1
  have hB := (V0808MixedT4SignedTapeBounds.actual D hξ hpaths ht he).1
  have mS : Measurable S :=
    (hD.comp (probe_measurable D v)).stronglyMeasurable.integral_prod_right'.measurable
  have iS : Integrable S ρ := (on_tape D ha hv rv hMom _ hD hB).integral_prod_left
  obtain ⟨hc,hc'⟩ := V0808MixedT4NativeQ.retained_mass_bounds D
  refine ⟨fun p=>S p/V p,mS.div mV,?_,?_⟩
  · refine (iS.norm.const_mul (10/9:ℝ)).mono' (mS.div mV).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (s:=Icc a (a+1)) measurableSet_Icc]
      with p hp
    have hp₀ := (spare_variance_bounds hc hc' (ha.trans hp.1)).1
    have hP : 0<V p := (by norm_num : (0:ℝ)<9/10).trans_le hp₀
    change ‖S p/V p‖≤(10/9:ℝ)*‖S p‖
    rw [norm_div,Real.norm_of_nonneg hP.le]
    have hS₀ : 0≤(10/9:ℝ)*‖S p‖ := by positivity
    apply (div_le_iff₀ hP).2
    calc
      ‖S p‖ = ((10/9:ℝ)*‖S p‖)*(9/10) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp₀ hS₀
  · intro p hp
    have hp₀ : 10≤p := ha.trans hp.1
    have hpv : p<v := by linarith only [hp.2,hv.1]
    obtain ⟨rp,_⟩ := V0808MixedT4NativeLowerSections.pinned_factor D hξ hpaths ht hp₀ E he hE hEi
    have hPres := preservation D hξ hpaths ht hp₀ hpv he rp rv
    let r := fun z : High D=>((p,z.1.2),(z.1.1,z.2))
    have mr : Measurable r := (measurable_const.prodMk measurable_fst.snd).prodMk
      (measurable_fst.fst.prodMk measurable_snd)
    have hAE : (diffCore D E t ∘ r) =ᵐ[(D.fullLaw E p).map (split D.spare)] lowerDerivative D E t p :=
      (low_carrier D E p).mono (fun z hz=>(agreement D hξ hpaths ht he z.1.2 hz z.1.1 z.2).1)
    have hS : S p=∫ z,lowerDerivative D E t p z ∂(D.fullLaw E p).map (split D.spare) := by
      have hMeasure : (μ.prod γ).map (tapeRead D p v)=(D.fullLaw E p).map (split D.spare) :=
        hPres.map_eq
      have hMap : AEStronglyMeasurable (diffCore D E t ∘ r) ((μ.prod γ).map (tapeRead D p v)) :=
        (hD.comp mr).aestronglyMeasurable
      have h := integral_map hPres.measurable.aemeasurable hMap
      rw [hMeasure] at h
      exact h.symm.trans (integral_congr_ae hAE)
    exact congrArg (fun y : ℝ=>y/V p) hS

end
end ColdStartV13.V0808MixedT4SignedWindowRead
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedWindowRead.actual
