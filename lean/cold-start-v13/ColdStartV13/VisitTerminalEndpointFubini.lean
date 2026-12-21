import ColdStartV13.VisitTerminalCappedBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
namespace ColdStartV13.VisitTerminalEndpointFubini
open MeasureTheory Real Set Filter
open ColdStartV13.VisitTerminalCappedBracket
noncomputable section
def strip (D : ℝ→ℝ→ℝ) (z : ℝ×ℝ) : ℝ := cut z.1 (fun p=>|D z.1 p|) z.2
theorem comparison (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ p ∂ρ,10≤p)
    (C D : ℝ→ℝ→ℝ) (hD : Measurable (Function.uncurry D)) (hC : Measurable (fun p=>C (1/p) p-C 0 p))
    (B : ℝ) (_hB : 0≤B)
    (hD₁ : ∀ᵐ p ∂ρ, ContinuousOn (fun h=>C h p) (Icc 0 (1/p)) ∧
      ∀h∈Ioo 0 (1/p),HasDerivAt (fun h=>C h p) (D h p) h)
    (hprice : ∀h∈Ioc (0:ℝ) (1/10),Integrable (fun p=>strip D (h,p)) ρ ∧
      (∫ p,strip D (h,p) ∂ρ)≤B) :
    Integrable (fun p=>C (1/p) p-C 0 p) ρ ∧
    (∫p,|C (1/p) p-C 0 p| ∂ρ)≤B/10 := by
  let σ := (volume : Measure ℝ).restrict (Ioc 0 (1/10))
  let f := strip D
  have hm : Measurable f := by
    change Measurable (fun z:ℝ×ℝ=>if z.2≤1/z.1 then |D z.1 z.2| else 0)
    exact (continuous_abs.measurable.comp hD).piecewise (measurableSet_le measurable_snd (measurable_const.div measurable_fst)) measurable_const
  have nn (z : ℝ×ℝ) : 0≤f z := by dsimp [f,strip,cut]; split <;> positivity
  have hs : ∀ᵐ h ∂σ, h∈Ioc (0:ℝ) (1/10) := ae_restrict_mem measurableSet_Ioc
  have hν : IsFiniteMeasure σ := by dsimp [σ]; infer_instance
  have hP : Integrable f (σ.prod ρ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · exact hs.mono fun h hh=>(hprice h hh).1
    · have hme : StronglyMeasurable (fun h=>∫p,‖f (h,p)‖ ∂ρ) := hm.stronglyMeasurable.norm.integral_prod_right'
      apply (integrable_const B).mono' hme.aestronglyMeasurable
      filter_upwards [hs] with h hh
      have hEq (p : ℝ) : ‖f (h,p)‖=f (h,p) := Real.norm_of_nonneg (nn _)
      simp only [hEq,Real.norm_of_nonneg (integral_nonneg (fun p=>nn (h,p)))]
      exact (hprice h hh).2
  have hpoint : ∀ᵐ p ∂ρ, |C (1/p) p-C 0 p|≤∫ h,f (h,p) ∂σ := by
    filter_upwards [hρ,hD₁,hP.prod_left_ae] with p hp hc hi
    have hp₀ : 0<p := by linarith
    have hin : 1/p≤1/10 := (div_le_div_iff₀ hp₀ (by norm_num : (0:ℝ)<10)).2 (by linarith)
    have h0 : 0≤1/p := by positivity
    have hsub : Ioc (0:ℝ) (1/p)⊆Ioc 0 (1/10) := Ioc_subset_Ioc_right hin
    have hf₀ : IntegrableOn (fun h=>f (h,p)) (Ioc 0 (1/10)) volume := hi
    have heq : EqOn (fun h=>f (h,p)) (fun h=>|D h p|) (Ioc 0 (1/p)) := by
      intro h hh
      have hc0 : p≤1/h := (le_div_iff₀ hh.1).2 (by linarith only [(le_div_iff₀ hp₀).1 hh.2])
      change (if p≤1/h then |D h p| else 0)=_
      split <;> simp_all
    have hIa := (hf₀.mono_set hsub).congr_fun heq measurableSet_Ioc
    have hID : IntegrableOn (fun h=>D h p) (Ioc 0 (1/p)) volume :=
      hIa.mono' ((hD.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (ae_of_all _ fun _=>le_rfl)
    have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 hc.1 hc.2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).2 hID)
    rw [←ha,intervalIntegral.integral_of_le h0]
    apply abs_integral_le_integral_abs.trans
    rw [←setIntegral_congr_fun measurableSet_Ioc heq]
    exact setIntegral_mono_set hf₀ (ae_of_all _ (fun h=>nn (h,p))) (Filter.Eventually.of_forall hsub)
  have hS := hP.integral_prod_right
  have hI := hS.mono' hC.aestronglyMeasurable hpoint
  refine ⟨hI,(integral_mono_ae hI.abs hS hpoint).trans ?_⟩
  rw [←integral_prod_symm _ hP,integral_prod _ hP]
  have hle : (∫h,∫p,f (h,p) ∂ρ ∂σ) ≤ ∫ _ : ℝ,B ∂σ :=
    integral_mono_ae hP.integral_prod_left (integrable_const _) (hs.mono fun h hh=>(hprice h hh).2)
  apply hle.trans_eq
  change (∫_ in Ioc (0:ℝ) (1/10), B)=_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (by norm_num)]
  simp; ring
end
end ColdStartV13.VisitTerminalEndpointFubini
#print axioms ColdStartV13.VisitTerminalEndpointFubini.comparison
