import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Prod

/-! Dimension-free root-mean-square estimates for the source
comparison errors. Finiteness is explicit because ENNReal.toReal
otherwise assigns zero to an infinite seminorm. -/
namespace ColdStartV13.VisitRMS

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

def rms (μ : Measure Ω) (f : Ω → E) : ℝ := (eLpNorm f 2 μ).toReal

omit [NormedSpace ℝ E] in
theorem rms_nonneg (μ : Measure Ω) (f : Ω → E) : 0 ≤ rms μ f := ENNReal.toReal_nonneg

omit [NormedSpace ℝ E] in
theorem rms_sub_le (μ : Measure Ω) {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : rms μ (f-g) ≤ rms μ f+rms μ g := by
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.ne,hg.ne⟩)
    (eLpNorm_sub_le (by norm_num : (1:ℝ≥0∞)≤2))).trans_eq ?_
  exact ENNReal.toReal_add hf.ne hg.ne


omit [NormedSpace ℝ E] in
theorem rms_add_le (μ : Measure Ω) {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : rms μ (f+g) ≤ rms μ f+rms μ g := by
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.ne,hg.ne⟩)
    (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞)≤2))).trans_eq ?_
  exact ENNReal.toReal_add hf.ne hg.ne

theorem rms_smul (μ : Measure Ω) (a : ℝ) (f : Ω → E) :
    rms μ (a • f) = |a| * rms μ f := by
  simp only [rms,eLpNorm_const_smul,ENNReal.toReal_mul,toReal_enorm,Real.norm_eq_abs]

omit [NormedSpace ℝ E] in
theorem rms_sum_le {I : Type*} (μ : Measure Ω) (s : Finset I) (f : I → Ω → E)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    rms μ (fun z => ∑ i ∈ s, f i z) ≤ ∑ i ∈ s, rms μ (f i) := by
  have hTop (i) (hi : i ∈ s) : eLpNorm (f i) 2 μ ≠ ∞ := (hf i hi).ne
  simp only [rms]
  rw [← ENNReal.toReal_sum hTop]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hTop) ?_
  have he : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by funext z; simp
  rw [he]
  exact eLpNorm_sum_le (by norm_num : (1:ℝ≥0∞)≤2)

theorem rms_weighted_sum_le {I : Type*} [Fintype I] (μ : Measure Ω)
    (w : I → ℝ) (f : I → Ω → E) (hf : ∀ i, MemLp (f i) 2 μ) :
    MemLp (fun z => ∑ i, w i • f i z) 2 μ ∧
    rms μ (fun z => ∑ i, w i • f i z) ≤ ∑ i, |w i| * rms μ (f i) := by
  refine ⟨memLp_finsetSum _ (fun i _ => (hf i).const_smul (w i)),?_⟩
  have h := rms_sum_le μ Finset.univ (fun i => w i • f i)
    (fun i _ => (hf i).const_smul (w i))
  simpa only [Pi.smul_apply,rms_smul] using h

omit [NormedSpace ℝ E] in
theorem rms_le_of_real_dominator (μ : Measure Ω) {f : Ω → E} {g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ)
    (hle : ∀ᵐ z ∂μ, ‖f z‖ ≤ g z) : MemLp f 2 μ ∧ rms μ f ≤ rms μ g := by
  have hb : eLpNorm f 2 μ ≤ eLpNorm g 2 μ := eLpNorm_mono_ae_real hf hle
  exact ⟨hb.trans_lt hg,ENNReal.toReal_mono hg.ne hb⟩

section Product

variable {H T : Type*} [MeasurableSpace H] [MeasurableSpace T]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [NormedSpace ℝ E] in
private theorem sq_eLpNorm (μ : Measure Ω) {g : Ω → E} (hg : Measurable g) :
    (eLpNorm g 2 μ)^2 = ∫⁻ z, ‖g z‖ₑ ^ (2 : ℕ) ∂μ := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (μ:=μ) (p:=(2:NNReal))
    (by norm_num) hg.aestronglyMeasurable
  simpa only [NNReal.coe_ofNat,ENNReal.coe_ofNat,ENNReal.rpow_two] using he

omit [NormedSpace ℝ E] in
/-- A uniform conditional clock error remains the same RMS error after
selecting a random retained history. No pointwise error bound is used. -/
theorem rms_prod_le_of_all_slices (μ : Measure H) [IsProbabilityMeasure μ]
    (ν : Measure T) [SFinite ν] (g : H×T → E) (hg : Measurable g)
    {B : ℝ} (hB : 0≤B) (hl : ∀ h, MemLp (fun z => g (h,z)) 2 ν)
    (he : ∀ h, rms ν (fun z => g (h,z)) ≤ B) :
    MemLp g 2 (μ.prod ν) ∧ rms (μ.prod ν) g ≤ B := by
  have hMe : Measurable (fun z => ‖g z‖ₑ^(2:ℕ)) := hg.enorm.pow_const _
  have hSlice (h : H) : (∫⁻ z, ‖g (h,z)‖ₑ^(2:ℕ) ∂ν) ≤ (ENNReal.ofReal B)^2 := by
    have hg' : Measurable (fun z : T => g (h,z)) := hg.comp measurable_prodMk_left
    rw [← sq_eLpNorm ν hg']
    have hh : eLpNorm (fun z => g (h,z)) 2 ν ≤ ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_toReal (hl h).ne]
      exact ENNReal.ofReal_le_ofReal (he h)
    exact pow_le_pow_left' hh 2
  have hs : (eLpNorm g 2 (μ.prod ν))^2 ≤ (ENNReal.ofReal B)^2 := by
    rw [sq_eLpNorm _ hg,lintegral_prod _ hMe.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : H, (ENNReal.ofReal B)^2 ∂μ := lintegral_mono hSlice
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  have hb : eLpNorm g 2 (μ.prod ν) ≤ ENNReal.ofReal B := by
    exact (ENNReal.rpow_le_rpow_iff (show (0:ℝ)<2 by norm_num)).1 (by
      simpa only [ENNReal.rpow_two] using hs)
  exact ⟨hb.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hB)⟩

omit [NormedSpace ℝ E] in
theorem rms_lift_joint_product {μ : Measure H} [IsProbabilityMeasure μ]
    {ν : Measure T} [SFinite ν] {η : Measure Ω} {pick : Ω → H×T}
    (hp : MeasurePreserving pick η (μ.prod ν)) (g : H×T → E) (hg : Measurable g)
    {B : ℝ} (hB : 0≤B) (hl : ∀ h, MemLp (fun z => g (h,z)) 2 ν)
    (he : ∀ h, rms ν (fun z => g (h,z)) ≤ B) :
    MemLp (g ∘ pick) 2 η ∧ rms η (g ∘ pick) ≤ B := by
  obtain ⟨hm,hb⟩ := rms_prod_le_of_all_slices μ ν g hg hB hl he
  have hn : MemLp g 2 (η.map pick) := hp.map_eq.symm ▸ hm
  refine ⟨hn.comp_of_map hp.aemeasurable,?_⟩
  simpa only [rms,eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hp] using hb

end Product
end
end ColdStartV13.VisitRMS
