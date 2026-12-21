import ColdStartV13.VisitSparePrecisionSpeed

/-!
# Exact noise gap across a shifted precision block

This proves the quantitative r=α(p)/α(v) estimate used for Gaussian
smoothing in Appendix B. The lower and upper precision values are not
treated as independent or averaged at this stage.
-/

namespace ColdStartV13.VisitPrecisionGap

open Real VisitSparePrecisionSpeed

noncomputable section

def relativeGain (c p v : ℝ) : ℝ := √(spareVariance c p)/√(spareVariance c v)

theorem relative_gain_gap {c p v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (hp : 10 ≤ p) (hpv : p ≤ v) :
    1-(relativeGain c p v)^2 =
      (v-p)/((1+p)*(1+v)*spareVariance c v) := by
  obtain ⟨hp0,_⟩ := spare_variance_bounds hc₀ hc₁ hp
  obtain ⟨hv0,_⟩ := spare_variance_bounds hc₀ hc₁ (hp.trans hpv)
  have hp' : 0 ≤ spareVariance c p := by linarith
  have hv' : 0 < spareVariance c v := by linarith
  unfold relativeGain
  rw [div_pow,Real.sq_sqrt hp',Real.sq_sqrt hv'.le]
  have hP : 1+p ≠ 0 := by linarith
  have hV : 1+v ≠ 0 := by linarith
  field_simp [hv'.ne']
  unfold spareVariance
  field_simp
  ring

theorem shifted_block_gap {c p v a : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (ha : 10 ≤ a) (hp : p ∈ Set.Icc a (a+1)) (hv : v ∈ Set.Icc (a+2) (a+3)) :
    1/(4*v^2) ≤ 1-(relativeGain c p v)^2 := by
  have hp' : 10 ≤ p := ha.trans hp.1
  have hv' : 10 ≤ v := by linarith [hv.1]
  have hD : 1 ≤ v-p := by linarith [hp.2,hv.1]
  have hPv : p ≤ v := by linarith
  obtain ⟨hvlo,hvhi⟩ := spare_variance_bounds hc₀ hc₁ hv'
  have hV : 0 < spareVariance c v := by linarith
  have hP : 0 < 1+p := by linarith
  have hQ : 0 < 1+v := by linarith
  have hv0 : 0 < v := by linarith
  rw [relative_gain_gap hc₀ hc₁ hp' hPv]
  calc
    _ ≤ 1 / ((1+p)*(1+v)*spareVariance c v) := by
      apply one_div_le_one_div_of_le (by positivity)
      calc
        _ ≤ (1+v)*(1+v)*1 := by gcongr
        _ ≤ (2*v)*(2*v)*1 := by gcongr <;> linarith
        _ = _ := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hD (by positivity)

theorem shifted_block_noise_norm {c p v a : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (ha : 10 ≤ a) (hp : p ∈ Set.Icc a (a+1)) (hv : v ∈ Set.Icc (a+2) (a+3)) :
    (√(1-(relativeGain c p v)^2))⁻¹ ≤ 2*v := by
  have hv₀ : 0 < v := by linarith [hv.1]
  have hBase : 0 < 1/(4*v^2) := by positivity
  have hGap := shifted_block_gap hc₀ hc₁ ha hp hv
  have hNs : 0 < √(1-(relativeGain c p v)^2) := Real.sqrt_pos.mpr (hBase.trans_le hGap)
  have hP : 0 < 2*v := by positivity
  have hs : (2*v)⁻¹≤√(1-(relativeGain c p v)^2) := by
    apply (Real.le_sqrt (by positivity) (hBase.trans_le hGap).le).2
    calc
      _ = 1/(4*v^2) := by rw [inv_pow]; ring
      _ ≤ _ := hGap
  simpa only [inv_inv] using inv_le_inv₀ hNs (inv_pos.mpr hP) |>.2 hs

end
end ColdStartV13.VisitPrecisionGap
