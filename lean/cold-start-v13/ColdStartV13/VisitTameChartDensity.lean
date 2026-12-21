import ColdStartV13.VisitStackPriceCalculus
import ColdStartV13.VisitGaussianChartTransport
import ColdStartV13.VisitStackJacobianEnvelope

namespace ColdStartV13.VisitTameChartDensity
open MeasureTheory
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.VisitGaussianChartTransport
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitFreshRootHigher
open ColdStartV13.VisitStackJacobianEnvelope ColdStartV13.VisitFullArrayChart
open ColdStartV13.RelativeDeBruijn
open scoped NNReal
noncomputable section

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [MeasurableSpace S] [BorelSpace S]

/-- Pullback by the exact inverse with its genuine Jacobian: Gaussian
upper/lower envelopes and the polynomial relative derivative bound
survive the complete chart (not just a projected marginal). -/
theorem tame_density_after_priced_chart (μ : Measure S) [μ.IsAddHaarMeasure]
    (e : S ≃ S) (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (hF : Priced e) (hI : Priced e.symm) (f : S → ℝ) (hf : ContDiff ℝ 2 f)
    {k : ℕ} (hT : TameRatio f k) :
    let g := fun y => |(fderiv ℝ e.symm y).det| * f (e.symm y)
    (densityLaw μ f).map e = densityLaw μ g ∧ ContDiff ℝ 2 g ∧ TameRatio g k := by
  intro g
  obtain ⟨Kf, Mf, hPF⟩ := hF
  obtain ⟨Ki, Mi, hPI⟩ := hI
  have hfP (x : S) : 0 < f x := by
    obtain ⟨_,_,L,_,b,_,_,hL,_,_,_,_,hLow,_⟩ := hT
    exact lt_of_lt_of_le (mul_pos hL (Real.exp_pos _)) (hLow x)
  have hG := positive_C2_density_of_chart μ e he hi f hf hfP
  refine ⟨hG.1,hG.2.1,?_⟩
  let j := fun y => |(fderiv ℝ e.symm y).det|
  obtain ⟨hj,lo,hiJ,B,hlo,hhi,hB,hj0,hj1⟩ :=
    inverse_absdet_bounds e he hi hPF.lip hPI.lip
  have hCo (x : S) : ‖x‖ ≤ (1+(Kf:ℝ))*‖e.symm x‖+‖e 0‖ := by
    have h := hPF.lip.norm_sub_le (e.symm x) 0
    rw [e.apply_symm_apply,sub_zero] at h
    calc
      ‖x‖ = ‖(x-e 0)+e 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-e 0‖+‖e 0‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_left
        (h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))) _
  let E := 1+(Ki:ℝ)+‖e.symm 0‖
  have hE : 0 < E := by dsimp [E]; positivity
  have hUp (x : S) : ‖e.symm x‖ ≤ E*(1+‖x‖) := by
    have h := hPI.lip.norm_sub_le x 0
    rw [sub_zero] at h
    calc
      ‖e.symm x‖ = ‖(e.symm x-e.symm 0)+e.symm 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖e.symm x-e.symm 0‖+‖e.symm 0‖ := norm_add_le _ _
      _ ≤ (Ki:ℝ)*‖x‖+‖e.symm 0‖ := add_le_add_left h _
      _ ≤ _ := by
        dsimp [E]
        nlinarith only [Ki.coe_nonneg,norm_nonneg x,mul_nonneg (norm_nonneg (e.symm 0)) (norm_nonneg x)]
  have hDF (x : S) : ‖fderiv ℝ e.symm x‖ ≤ (Ki:ℝ) :=
    (hPI.diff x).hasFDerivAt.le_of_lipschitz hPI.lip
  have hDF₂ (x : S) : ‖fderiv ℝ (fderiv ℝ e.symm) x‖ ≤ (Mi:ℝ) :=
    ((hi.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt.le_of_lipschitz hPI.dlip
  have hDJ (x : S) : ‖fderiv ℝ j x‖ ≤ (B*(Mi:ℝ))*(1+‖x‖)^k :=
    ((hj1 x).trans (mul_le_mul_of_nonneg_left (hDF₂ x) hB.le)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp) : 1 ≤ (1+‖x‖)^k))
  have h := tame_chart_pullback hT e.symm j (hi.of_le (by norm_num)) (hj.of_le (by norm_num))
    (show 0 < 1+(Kf:ℝ) by positivity) hE Ki.coe_nonneg hlo hhi
    (mul_nonneg hB.le Mi.coe_nonneg) hCo hUp hDF hj0 hDJ
  simpa only [g,j,mul_comm] using h

#print axioms tame_density_after_priced_chart
end
end ColdStartV13.VisitTameChartDensity
