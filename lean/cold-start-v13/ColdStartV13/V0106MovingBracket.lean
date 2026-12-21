import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ColdStartV13.StandardAxiomAudit

/-! A signed observable need only be Borel under a smooth increasing
transport of its precision interval. The splitting below displays both
boundary strips; only the transport and its weight are differentiated. -/
namespace ColdStartV13.V0106MovingBracket
open MeasureTheory Set Real
noncomputable section

theorem bounded_interval {f : ℝ→ℝ} {a b S : ℝ} (hab : a≤b) (hf : Measurable f)
    (hS : ∀x∈Icc a b, |f x|≤S) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  apply Integrable.of_bound hf.aestronglyMeasurable S
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hS x ⟨hx.1.le,hx.2⟩

theorem transport {a b δ S : ℝ} {f f' W G : ℝ→ℝ} (hab : a≤b)
    (hfa : f a≤a) (hfb : f b≤b) (hm : f a≤f b)
    (hW : IntervalIntegrable W volume a b)
    (hR : IntervalIntegrable (fun x=>G (f x)*f' x) volume a b)
    (hG : Measurable G) (hB : ∀u∈Icc (f a) b, |G u|≤S)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀x∈Ioo a b,HasDerivAt f (f' x) x) (hp : ∀x∈Ioo a b,0≤f' x)
    (hΔ : ∀x∈Icc a b, |W x-G (f x)*f' x|≤δ) :
    |(∫x in a..b,W x)-(∫x in a..b,G x)|≤δ*(b-a)+S*((a-f a)+(b-f b)) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g:=G)
    (show ContinuousOn f (uIcc a b) from uIcc_of_le hab ▸ hf)
    (by simpa only [min_eq_left hab,max_eq_right hab] using hd)
    (by simpa only [min_eq_left hab,max_eq_right hab] using hp)
  change (∫x in a..b,G (f x)*f' x)=_ at hsub
  have hi {u v : ℝ} (h0:f a≤u) (h1:u≤v) (h2:v≤b) : IntervalIntegrable G volume u v :=
    bounded_interval h1 hG
      (fun x hx=>hB x ⟨h0.trans hx.1,hx.2.trans h2⟩)
  have hh₁ := intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hm hfb) (hi hm hfb le_rfl)
  have hh₂ := intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hfa hab) (hi hfa hab le_rfl)
  have hstr {u v : ℝ} (h0:f a≤u) (h1:u≤v) (h2:v≤b) : |∫x in u..v,G x|≤S*(v-u) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f:=G) (a:=u) (b:=v) (C:=S) (by
      intro x hx
      rw [uIoc_of_le h1] at hx
      exact hB x ⟨h0.trans hx.1.le,hx.2.trans h2⟩)
    simpa only [norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)] using h
  have hmain := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (C:=δ)
    (f:=fun x=>W x-G (f x)*f' x) (by
      intro x hx
      rw [uIoc_of_le hab] at hx
      exact hΔ x ⟨hx.1.le,hx.2⟩)
  rw [norm_eq_abs,intervalIntegral.integral_sub hW hR,hsub,abs_of_nonneg (sub_nonneg.mpr hab)] at hmain
  have ha := hstr le_rfl hfa hab
  have hb := hstr hm hfb le_rfl
  rw [abs_le] at hmain ha hb ⊢
  constructor <;> linarith [hmain.1,hmain.2,ha.1,ha.2,hb.1,hb.2]

end
end ColdStartV13.V0106MovingBracket
#assert_standard_axioms ColdStartV13.V0106MovingBracket.transport
