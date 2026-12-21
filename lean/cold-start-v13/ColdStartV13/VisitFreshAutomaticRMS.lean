import ColdStartV13.VisitFreshSignedMean
open private radial from ColdStartV13.VisitFreshSignedFit
namespace ColdStartV13.VisitFreshAutomaticRMS
open Set MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
variable {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
theorem of_lip (Γ : Measure W) [IsGaussian Γ] (f : W→H) {k : ℝ≥0} (hL : LipschitzWith k f) :
    MemLp f 2 Γ := by
  have hh (z : W) : ‖f z‖≤(‖f 0‖+(k:ℝ))*(1+‖z‖)^1 := by
    have h := hL.norm_sub_le z 0
    rw [sub_zero] at h
    apply ((norm_le_norm_add_norm_sub' (f z) (f 0)).trans (add_le_add_right h _)).trans
    nlinarith only [k.coe_nonneg,mul_nonneg (norm_nonneg (f 0)) (norm_nonneg z)]
  exact (radial Γ f hL.continuous _ (by positivity) 1 hh).1

theorem diffs (Γ : Measure W) [IsGaussian Γ] (Φ dΦ χ : W→H)
    (V Ψ : W→W) (hψ : MeasurePreserving Ψ Γ Γ) (hV : Continuous V) (hχ : ContDiff ℝ 1 χ)
    {k : ℝ≥0} (hL : LipschitzWith k χ) (A P₁ Pv : ℝ)
    (ha : ∀ z,‖V z‖≤A*(1+‖z‖)) (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ dΦ)
    (h1 : ∀ z,‖fderiv ℝ Φ z‖≤P₁) (hv : ∀ z,‖fderiv ℝ dΦ z‖≤Pv) :
    MemLp (fun z=>Φ z-χ (Ψ z)) 2 Γ ∧
    MemLp (fun z=>dΦ z-fderiv ℝ χ (Ψ z) (V (Ψ z))) 2 Γ := by
  have A₀ : 0≤A := by simpa only [norm_zero,add_zero,mul_one] using (norm_nonneg _).trans (ha 0)
  have h10 := (ContinuousLinearMap.opNorm_nonneg _).trans (h1 0)
  have hv0 := (ContinuousLinearMap.opNorm_nonneg _).trans (hv 0)
  have hfl : LipschitzWith (NNReal.mk P₁ h10) Φ := lipschitzWith_of_nnnorm_fderiv_le hΦ (fun z=>by exact_mod_cast h1 z)
  have hfd : LipschitzWith (NNReal.mk Pv hv0) dΦ := lipschitzWith_of_nnnorm_fderiv_le hdΦ (fun z=>by exact_mod_cast hv z)
  have hD (z : W) : ‖fderiv ℝ χ z (V z)‖≤((k:ℝ)*A)*(1+‖z‖)^1 := by
    have hh : ‖fderiv ℝ χ z‖≤(k:ℝ) := norm_fderiv_le_of_lipschitz ℝ hL
    exact ((fderiv ℝ χ z).le_opNorm (V z)).trans ((mul_le_mul hh (ha z) (norm_nonneg _) k.coe_nonneg).trans_eq (by ring))
  have hr := (radial Γ (fun z=>fderiv ℝ χ z (V z)) ((hχ.continuous_fderiv one_ne_zero).clm_apply hV)
    ((k:ℝ)*A) (mul_nonneg k.coe_nonneg A₀) 1 hD).1
  exact ⟨(of_lip Γ Φ hfl).sub ((of_lip Γ χ hL).comp_measurePreserving hψ),
    (of_lip Γ dΦ hfd).sub (hr.comp_measurePreserving hψ)⟩
#print axioms diffs
end
end ColdStartV13.VisitFreshAutomaticRMS
