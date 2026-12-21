import ColdStartV13.V0903ActualLengthDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace ColdStartV13.V0903ActualLengthWindow
open Set Filter Real MeasureTheory Topology
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitLengthEnds
noncomputable section

/-- The compact integration-by-parts identity on the exact controller
length density. No premise is needed on the density boundary or slope. -/
theorem native_shear (D T C : ℝ → ℝ) (c : ℝ)
    (hD : ContinuousOn D (Icc lo hi))
    (hD' : ∀ s ∈ Ioo lo hi, HasDerivAt D (c*T s+C s) s)
    (hintD : IntervalIntegrable (fun s => c*T s+C s) volume lo hi)
    (hintT : IntervalIntegrable (fun s => density s*T s) volume lo hi)
    (hintC : IntervalIntegrable (fun s => density s*C s) volume lo hi) :
    c*(∫ s in lo..hi, density s*T s) =
      -(∫ s in lo..hi, densitySlope s*D s)-(∫ s in lo..hi, density s*C s) := by
  have hP : ContinuousOn density (uIcc lo hi) := by
    simpa only [uIcc_of_le lo_lt_hi.le] using continuousOn_density
  have hDc : ContinuousOn D (uIcc lo hi) := by
    simpa only [uIcc_of_le lo_lt_hi.le] using hD
  have hPd : ∀ s ∈ Ioo (min lo hi) (max lo hi), HasDerivAt density (densitySlope s) s := by
    simpa only [min_eq_left lo_lt_hi.le,max_eq_right lo_lt_hi.le] using
      (fun s hs => hasDerivAt_density (s:=s) hs : ∀ s ∈ Ioo lo hi, HasDerivAt density (densitySlope s) s)
  have hDd : ∀ s ∈ Ioo (min lo hi) (max lo hi), HasDerivAt D (c*T s+C s) s := by
    simpa only [min_eq_left lo_lt_hi.le,max_eq_right lo_lt_hi.le] using hD'
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hP hDc hPd hDd densitySlope_integrable hintD
  simp only [density_lo,density_hi,zero_mul,sub_zero,zero_sub] at h
  have he : (fun s => density s*(c*T s+C s)) =
      (fun s => c*(density s*T s)+density s*C s) := by funext s; ring
  rw [he,intervalIntegral.integral_add (hintT.const_mul c) hintC,
    intervalIntegral.integral_const_mul] at h
  linarith only [h]

/-- The actual length-law average, as the integral on the compact support.
The values at the two endpoints do not change the law. -/
theorem average_eq_window (d t : ℕ) (T : ℝ → ℝ) :
    (∫ s, T s ∂law d t) = ∫ s in lo..hi, density s*T s := by
  rw [law_integral_eq_length_density, intervalIntegral.integral_of_le lo_lt_hi.le,
    integral_Ioc_eq_integral_Ioo]
  have vanish : ∀ r ∉ Ioo lo hi, density r*T r=0 := by
    intro r hr
    rw [density, indicator_of_notMem hr, zero_mul]
  have hsub : Ioo lo hi ⊆ Ioo (0:ℝ) hi := by
    intro r hr
    exact ⟨(show (0:ℝ) < lo by norm_num [lo]).trans hr.1,hr.2⟩
  have vanish' : ∀ r ∉ Ioo (0:ℝ) hi, density r*T r=0 :=
    fun r hr => vanish r (fun hs => hr (hsub hs))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=volume) vanish',
    setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=volume) vanish]

theorem native_shear_average (d t : ℕ) (D T C : ℝ → ℝ) (c : ℝ)
    (hD : ContinuousOn D (Icc lo hi))
    (hD' : ∀ s ∈ Ioo lo hi, HasDerivAt D (c*T s+C s) s)
    (hintD : IntervalIntegrable (fun s => c*T s+C s) volume lo hi)
    (hintT : IntervalIntegrable (fun s => density s*T s) volume lo hi)
    (hintC : IntervalIntegrable (fun s => density s*C s) volume lo hi) :
    c*(∫ s, T s ∂law d t) =
      -(∫ s in lo..hi, densitySlope s*D s)-(∫ s, C s ∂law d t) := by
  rw [average_eq_window d t T, average_eq_window d t C]
  exact native_shear D T C c hD hD' hintD hintT hintC

end
end ColdStartV13.V0903ActualLengthWindow

#assert_standard_axioms ColdStartV13.V0903ActualLengthWindow.continuousOn_density

#assert_standard_axioms ColdStartV13.V0903ActualLengthWindow.native_shear

#assert_standard_axioms ColdStartV13.V0903ActualLengthWindow.native_shear_average
