import ColdStartV13.VisitLengthBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Density of the sampler's actual length draw

The compactly supported density is obtained from its exact survival.
A smooth extension of the interior primitive across the upper endpoint
avoids differentiating under a parameter-dependent set.
-/

namespace ColdStartV13.VisitLengthDensity

open MeasureTheory Set Real
open VisitLengthHazard VisitLengthBounds VisitLengthSurvival
open VisitGaussianSupply VisitOuterArithmetic VisitScheduledDriver

noncomputable section

def lo : ℝ := 1/32
def hi : ℝ := 1/16

theorem lo_eq : lo = hi/2 := by norm_num [lo,hi]

def sample {d : ℕ} (t : ℕ) (ω : Realization d) : ℝ :=
  sampleLength hi (readScalar ω t 0) (readScalar ω t 1)

theorem sample_measurable {d : ℕ} (t : ℕ) : Measurable (sample (d:=d) t) := by
  change Measurable (fun ω : Realization d =>
    sampleLength hi (ω (.inl (t,0))) (ω (.inl (t,1))))
  unfold sampleLength
  fun_prop

def law (d t : ℕ) : Measure ℝ := (baseMeasure d).map (sample t)

instance (d t : ℕ) : IsProbabilityMeasure (law d t) :=
  (Measure.isProbabilityMeasure_map_iff (sample_measurable t).aemeasurable).2 inferInstance

def density : ℝ → ℝ := (Ioo lo hi).indicator (interiorDensity hi)

theorem interior_nonneg {s : ℝ} (hs : s ∈ Ioo lo hi) : 0 ≤ interiorDensity hi s := by
  have hx := lengthX_interval (by norm_num [hi] : 0 < hi)
    (show s ∈ Ioo (hi/2) hi by rwa [← lo_eq])
  unfold interiorDensity hazardX
  exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hx.1.le)
    (mul_nonneg (by norm_num [hi]) (sq_nonneg _))) (Real.exp_pos _).le

theorem density_nonneg (s : ℝ) : 0 ≤ density s := by
  by_cases h : s ∈ Ioo lo hi
  · simpa [density,h] using interior_nonneg h
  · simp [density,h]

theorem density_measurable : Measurable density := by
  apply Measurable.indicator _ measurableSet_Ioo
  unfold interiorDensity hazardX survivalX lengthX
  fun_prop

theorem density_bound (s : ℝ) : density s ≤ 5529600*exp 1 := by
  by_cases hs : s ∈ Ioo lo hi
  · have h := tail_density_slope (s:=s) (L:=0)
      (show s ∈ Ioo ((1/16:ℝ)/2) (1/16) by rw [← show hi = (1/16:ℝ) by rfl,← lo_eq]; exact hs) le_rfl (by
        have hx := lengthX_interval (by norm_num : 0 < (1/16:ℝ))
          (show s ∈ Ioo ((1/16:ℝ)/2) (1/16) by rw [← show hi = (1/16:ℝ) by rfl,← lo_eq]; exact hs)
        have hh := precision_ge_one hx.1.le hx.2
        linarith)
    rw [density,indicator_of_mem hs,hi]
    simp at h
    linarith [abs_nonneg (deriv (interiorDensity (1/16)) s)]
  · simp only [density,indicator_of_notMem hs]
    positivity

theorem density_integrable : Integrable density := by
  let : IsFiniteMeasure (volume.restrict (Ioo lo hi)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have h : IntegrableOn (interiorDensity hi) (Ioo lo hi) := by
    refine Integrable.of_bound (by unfold interiorDensity hazardX survivalX lengthX; fun_prop)
      (5529600*exp 1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (interior_nonneg hx)]
    simpa [density,hx] using density_bound x
  exact h.integrable_indicator measurableSet_Ioo

def primitive (s : ℝ) : ℝ :=
  1-exp 1*expNegInvGlue (1-(lengthX hi s)^2)

theorem primitive_continuous : Continuous primitive := by
  unfold primitive lengthX
  fun_prop

theorem primitive_lo : primitive lo = 0 := by
  have h : lengthX hi lo = 0 := by norm_num [lengthX,lo,hi]
  norm_num [primitive,h,expNegInvGlue,← Real.exp_add]

theorem primitive_hi : primitive hi = 1 := by
  have h : lengthX hi hi = 1 := by norm_num [lengthX,hi]
  simp [primitive,h,expNegInvGlue]

theorem primitive_eq {s : ℝ} (hs : s ∈ Ioo lo hi) :
    primitive s = 1-survivalX (lengthX hi s) := by
  have hx := lengthX_interval (by norm_num [hi] : 0 < hi)
    (show s ∈ Ioo (hi/2) hi by rwa [← lo_eq])
  have hD : 0 < 1-(lengthX hi s)^2 :=
    sub_pos.mpr (by simpa using pow_lt_pow_left₀ hx.2 hx.1.le (by decide : 2 ≠ 0))
  rw [primitive,survivalX_eq_precision hx.1.le hx.2,precision,expNegInvGlue,ite_eq_right hD.not_ge,
    ← Real.exp_add,sub_eq_add_neg (1:ℝ) ((1-lengthX hi s^2)⁻¹)]

theorem primitive_deriv {s : ℝ} (hs : s ∈ Ioo lo hi) :
    HasDerivAt primitive (density s) s := by
  have hS : 0 < hi := by norm_num [hi]
  have hs' : s ∈ Ioo (hi/2) hi := by rwa [← lo_eq]
  have h := (actualSurvival_hasDerivAt (d:=1) (t:=0) hS hs').const_sub 1
  rw [neg_neg] at h
  rw [density,indicator_of_mem hs]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  rw [primitive_eq hr,actualSurvival_eq_X hS]
  rwa [← lo_eq]

private theorem primitive_interval {s : ℝ} (hl : lo ≤ s) (hh : s ≤ hi) :
    (∫ y in lo..s, density y) = primitive s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl
    (primitive_continuous.continuousOn (s:=Icc lo s))
    (fun x hx => primitive_deriv ⟨hx.1,hx.2.trans_le hh⟩)
    density_integrable.intervalIntegrable
  simpa only [primitive_lo,sub_zero] using h

theorem law_real_Ioi (d t : ℕ) (s : ℝ) :
    (law d t).real (Ioi s) = actualSurvival d t hi s := by
  rw [law,map_measureReal_apply (sample_measurable t) measurableSet_Ioi]
  rfl

private theorem sample_bounds {d : ℕ} (t : ℕ) (ω : Realization d) :
    lo ≤ sample t ω ∧ sample t ω ≤ hi := by
  let E := ((readScalar ω t 0)^2+(readScalar ω t 1)^2)/2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hs := Real.sqrt_le_sqrt ((div_le_iff₀ (by linarith : 0 < 1+E)).mpr (by linarith) :
    E/(1+E) ≤ 1)
  rw [Real.sqrt_one] at hs
  change lo ≤ (hi/2)*(1+√(E/(1+E))) ∧ (hi/2)*(1+√(E/(1+E))) ≤ hi
  constructor <;> norm_num [lo,hi]
  all_goals linarith [Real.sqrt_nonneg (E/(1+E))]

private theorem law_real_Iic_in {d t : ℕ} {s : ℝ} (hl : lo ≤ s) (hh : s ≤ hi) :
    (law d t).real (Iic s) = primitive s := by
  have hc : Iic s = (Ioi s)ᶜ := by ext x; simp
  rw [hc,measureReal_compl measurableSet_Ioi,probReal_univ,law_real_Ioi]
  rcases hl.eq_or_lt with rfl | hl
  · rw [primitive_lo]
    change 1 - (baseMeasure d).real {ω | lo < sampleLength hi (readScalar ω t 0) (readScalar ω t 1)} = 0
    have h := sampledLength_survival (d:=d) t (S:=hi) (u:=0)
      (by norm_num [hi]) le_rfl (by norm_num)
    norm_num [hi] at h
    norm_num [lo,hi,h]
  rcases hh.eq_or_lt with rfl | hh
  · rw [primitive_hi]
    have he : {ω : Realization d | hi < sample t ω} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun ω h => not_lt_of_ge (sample_bounds t ω).2 h
    change 1-(baseMeasure d).real {ω | hi < sample t ω} = _
    rw [he,measureReal_empty,sub_zero]
  rw [primitive_eq ⟨hl,hh⟩,actualSurvival_eq_X (by norm_num [hi])]
  rw [← lo_eq]
  exact ⟨hl,hh⟩

theorem law_eq_density (d t : ℕ) :
    law d t = volume.withDensity (fun s => ENNReal.ofReal (density s)) := by
  apply Measure.ext_of_Iic
  intro s
  rw [withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal density_integrable.integrableOn
      (ae_of_all _ density_nonneg)]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law d t) _)]
  change ENNReal.ofReal ((law d t).real (Iic s)) =
    ENNReal.ofReal (∫ x in Iic s, density x)
  congr 1
  by_cases hL : s < lo
  · have hz : (law d t).real (Iic s) = 0 := by
      rw [law,map_measureReal_apply (sample_measurable t) measurableSet_Iic]
      have he : sample (d:=d) t ⁻¹' Iic s = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun ω h => not_lt_of_ge ((sample_bounds t ω).1.trans (mem_Iic.mp h)) hL
      rw [he,measureReal_empty]
    rw [hz,eq_comm]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact indicator_of_notMem (fun h => not_lt_of_ge
      ((mem_Iic.mp hx).trans hL.le) h.1) _
  · have hl : lo ≤ s := le_of_not_gt hL
    let z := min s hi
    have hzlo : lo ≤ z := le_min hl (by norm_num [lo,hi])
    have hzhi : z ≤ hi := min_le_right _ _
    have hcz : (law d t).real (Iic s) = (law d t).real (Iic z) := by
      rw [law,map_measureReal_apply (sample_measurable t) measurableSet_Iic,
        map_measureReal_apply (sample_measurable t) measurableSet_Iic]
      congr 1
      ext ω
      change sample t ω ≤ s ↔ sample t ω ≤ min s hi
      exact ⟨fun h => le_min h (sample_bounds t ω).2,fun h => h.trans (min_le_left _ _)⟩
    rw [hcz,law_real_Iic_in hzlo hzhi,← primitive_interval hzlo hzhi,
      intervalIntegral.integral_of_le hzlo]
    symm
    calc
      _ = ∫ x in Iic s, (Ioo lo hi).indicator (interiorDensity hi) x := rfl
      _ = ∫ x in Iic s ∩ Ioo lo hi, interiorDensity hi x :=
        setIntegral_indicator measurableSet_Ioo
      _ = ∫ x in Ioc lo z ∩ Ioo lo hi, interiorDensity hi x := by
        have he : Iic s ∩ Ioo lo hi = Ioc lo z ∩ Ioo lo hi := by
          ext x
          simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_Ioc,z,le_min_iff]
          constructor
          · rintro ⟨h₁,h₂,h₃⟩
            exact ⟨⟨h₂,h₁,h₃.le⟩,h₂,h₃⟩
          · rintro ⟨⟨_,h₁,_⟩,h₂,h₃⟩
            exact ⟨h₁,h₂,h₃⟩
        rw [he]
      _ = _ := (setIntegral_indicator measurableSet_Ioo).symm

end
end ColdStartV13.VisitLengthDensity
