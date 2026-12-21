import ColdStartV13.VisitFreshVectorWork
import ColdStartV13.VisitFreshSignedFit
namespace ColdStartV13.VisitFreshSignedMean
open Real Set MeasureTheory ProbabilityTheory
open private radial from ColdStartV13.VisitFreshSignedFit
noncomputable section
variable {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
private local instance : CompleteSpace W := FiniteDimensional.complete ℝ W

omit [CompleteSpace H] in
/-- Integrability for the vector stationarity identity follows from the
same derivative bound as the RMS proof, with no tail hypothesis. -/
theorem of_slope (Γ : Measure W) [IsGaussian Γ] (f : W→H) (hf : Differentiable ℝ f)
    (P : ℝ) (hp : ∀ z,‖fderiv ℝ f z‖≤P) : Integrable f Γ := by
  have hp0 := (ContinuousLinearMap.opNorm_nonneg _).trans (hp 0)
  have hL : LipschitzWith (NNReal.mk P hp0) f := lipschitzWith_of_nnnorm_fderiv_le hf (fun z=>by exact_mod_cast hp z)
  have hh (z : W) : ‖f z‖≤(‖f 0‖+P)*(1+‖z‖)^1 := by
    have h := hL.norm_sub_le z 0
    rw [sub_zero] at h
    apply ((norm_le_norm_add_norm_sub' (f z) (f 0)).trans (add_le_add_right h _)).trans
    change ‖f 0‖+P*‖z‖≤_
    nlinarith only [hp0,mul_nonneg (norm_nonneg (f 0)) (norm_nonneg z)]
  exact (radial Γ f hf.continuous _ (by positivity) 1 hh).1.integrable (by norm_num)

theorem actual (Γ : Measure W) [IsGaussian Γ] (V : W→W) (hV : Continuous V)
    (Ψ : ℝ→W→W) (h0 : ∀ z,Ψ 0 z=z)
    (hJ : ContinuousOn (fun p : ℝ×W=>Ψ p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ))
    (hprev : ∀ t∈Icc (0:ℝ) 1, Γ.map (Ψ t)=Γ ∧ ContDiff ℝ 1 (Ψ t) ∧
      ∀ z, HasDerivAt (fun u=>Ψ u z) (V (Ψ t z)) t ∧ fderiv ℝ (Ψ t) z (V z)=V (Ψ t z))
    (Φ dΦ : W→H) (hΦ : ContDiff ℝ 1 Φ) (hdΦ : ContDiff ℝ 1 dΦ)
    (P₁ Pv : ℝ) (h1 : ∀ z,‖fderiv ℝ Φ z‖≤P₁) (hv : ∀ z,‖fderiv ℝ dΦ z‖≤Pv)
    (hΔ : MemLp (fun z=>dΦ z-fderiv ℝ Φ z (V z)) 2 Γ) :
    ‖∫ z,dΦ z ∂Γ‖^2≤∫ z,‖dΦ z-fderiv ℝ Φ z (V z)‖^2 ∂Γ := by
  exact VisitFreshVectorWork.fitted_mean Γ V hV Ψ h0 hJ
    (fun t ht=>⟨(hprev t ht).2.1.continuous.measurable,(hprev t ht).1⟩)
    (fun t ht z=>((hprev t ht).2.2 z).1) Φ dΦ hΦ
    (of_slope Γ Φ (hΦ.differentiable one_ne_zero) P₁ h1) (of_slope Γ dΦ (hdΦ.differentiable one_ne_zero) Pv hv) hΔ
#print axioms actual
end
end ColdStartV13.VisitFreshSignedMean
