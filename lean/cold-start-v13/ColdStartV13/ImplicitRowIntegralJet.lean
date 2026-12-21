import ColdStartV13.ImplicitRowTaylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Exact interchange of an analytic parameter jet with a row integral

A locally uniform integrable geometric bound gives the Taylor series
of the Bochner integral, with its actual Frechet coefficients. This
is a dominated-convergence step, separate from the proof of such an
envelope for the manuscript's implicit continuum flow.
-/

namespace ColdStartV13.ImplicitRowIntegralJet

open MeasureTheory Filter Finset
open ColdStartV13.ImplicitRowTaylor
open scoped ENNReal ContDiff

noncomputable section

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Coefficientwise Bochner integral as a true formal multilinear
series. The order-dependent multilinear output type is retained. -/
def integratedSeries (μ : Measure Ω) (p : Ω→FormalMultilinearSeries ℝ E F) :
    FormalMultilinearSeries ℝ E F := fun n=>∫ t,p t n ∂μ

omit [CompleteSpace E] in
/-- Exact evaluation of one integrated tensor coefficient. -/
theorem integratedSeries_apply (p : Ω→FormalMultilinearSeries ℝ E F)
    (hI : ∀ n,Integrable (fun t=>p t n) μ) (n : ℕ) (v : Fin n→E) :
    integratedSeries μ p n v = ∫ t,p t n v ∂μ := by
  unfold integratedSeries
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n=>E) F v).integral_comp_comm (hI n)).symm

omit [CompleteSpace E] in
/-- An integrable power-series envelope controls the true series
of the Bochner integral at its original input center. -/
theorem integrated_hasFPowerSeries (f : Ω→E→F) (p : Ω→FormalMultilinearSeries ℝ E F)
    (M : Ω→ℝ) (hM : Integrable M μ) (x : E) {R : NNReal} (hR : 0<R)
    (hI : ∀ n,Integrable (fun t=>p t n) μ)
    (hB : ∀ n,∀ᵐ t ∂μ,‖p t n‖*(R:ℝ)^n≤M t)
    (hAt : ∀ᵐ t ∂μ,HasFPowerSeriesOnBall (f t) (p t) x R) :
    HasFPowerSeriesOnBall (fun y=>∫ t,f t y ∂μ) (integratedSeries μ p) x R := by
  have hR' : (0:ℝ)<R := hR
  refine ⟨?_,ENNReal.coe_pos.mpr hR,?_⟩
  · apply (integratedSeries μ p).le_radius_of_bound (∫ t,M t ∂μ)
    intro n
    calc
      _ ≤ (∫ t,‖p t n‖ ∂μ)*(R:ℝ)^n :=
        mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (by positivity)
      _ = ∫ t,‖p t n‖*(R:ℝ)^n ∂μ := (integral_mul_const _ _).symm
      _ ≤ _ := integral_mono_ae ((hI n).norm.mul_const _) hM (hB n)
  · intro y hy0
    have hy : ‖y‖ < (R:ℝ) := by
      simpa [Metric.mem_eball,edist_zero_right] using hy0
    let w n := fun t=>p t n (fun _ : Fin n=>y)
    let ρ := ‖y‖/(R:ℝ)
    have hρ0 : 0≤ρ := div_nonneg (norm_nonneg _) hR'.le
    have hρ : ρ<1 := (div_lt_iff₀ hR').mpr (by simpa using hy)
    have hW (n : ℕ) : Integrable (w n) μ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n=>E) F (fun _=>y)).integrable_comp (hI n)
    have hDom (n : ℕ) : ∀ᵐ t ∂μ,‖w n t‖≤M t*ρ^n := by
      filter_upwards [hB n] with t ht
      have hE : ‖p t n‖ * ‖y‖^n = (‖p t n‖*(R:ℝ)^n)*ρ^n := by
        dsimp [ρ]
        rw [div_pow]
        field_simp
      calc
        _ ≤ ‖p t n‖ * ∏ _ : Fin n,‖y‖ := (p t n).le_opNorm _
        _ = (‖p t n‖*(R:ℝ)^n)*ρ^n := by simpa only [prod_const,card_univ,Fintype.card_fin] using hE
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (pow_nonneg hρ0 _)
    have hSum : Summable (fun n=>∫ t,‖w n t‖ ∂μ) := by
      apply Summable.of_nonneg_of_le (fun _=>integral_nonneg fun _=>norm_nonneg _)
        (f:=fun n=>(∫ t,M t ∂μ)*ρ^n)
      · intro n
        rw [← integral_mul_const]
        exact integral_mono_ae (hW n).norm (hM.mul_const _) (hDom n)
      · exact (summable_geometric_of_lt_one hρ0 hρ).mul_left _
    have hS := hasSum_integral_of_summable_integral_norm hW hSum
    have hV : (∫ t,∑' n,w n t ∂μ) = ∫ t,f t (x+y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hAt] with t ht
      exact (ht.hasSum hy0).tsum_eq
    rw [hV] at hS
    simpa only [w,integratedSeries_apply p hI] using hS

omit [CompleteSpace E] in
/-- With actual local Frechet jets as coefficients, the integral jet
at the point is the Bochner integral of those actual jets, not
merely an arbitrary analytic representation. -/
theorem integrated_actualJet (f : Ω→E→F)
    (M : Ω→ℝ) (hM : Integrable M μ) (x : E) {R : NNReal} (hR : 0<R)
    (hI : ∀ n,Integrable (fun t=>jet (f t) x n) μ)
    (hB : ∀ n,∀ᵐ t ∂μ,‖jet (f t) x n‖*(R:ℝ)^n≤M t)
    (hAt : ∀ᵐ t ∂μ,HasFPowerSeriesOnBall (f t) (jet (f t) x) x R)
    (n : ℕ) (v : Fin n→E) :
    jet (fun y=>∫ t,f t y ∂μ) x n v = ∫ t,jet (f t) x n v ∂μ := by
  classical
  have hS := integrated_hasFPowerSeries f (fun t=>jet (f t) x) M hM x hR hI hB hAt
  let P := integratedSeries μ (fun t=>jet (f t) x)
  have h0 := congrArg (fun T : E [×n]→L[ℝ] F => T v)
    (iteratedFDeriv_eq_perm_sum hS.hasFPowerSeriesAt n)
  simp only [_root_.sum_apply,ContinuousMultilinearMap.domDomCongr_apply] at h0
  have he (e : Equiv.Perm (Fin n)) :
      integratedSeries μ (fun t=>jet (f t) x) n (v ∘ e) =
        ∫ t,jet (f t) x n v ∂μ := by
    rw [integratedSeries_apply _ hI]
    apply integral_congr_ae
    filter_upwards [hAt] with t ht
    simp only [jet,smul_apply]
    rw [ht.hasFPowerSeriesAt.analyticAt.contDiffAt.iteratedFDeriv_comp_perm]
  have hSum : (∑ e : Equiv.Perm (Fin n),P n (v∘e)) =
      n.factorial • (∫ t,jet (f t) x n v ∂μ) := by
    calc
      _ = ∑ _ : Equiv.Perm (Fin n), (∫ t,jet (f t) x n v ∂μ) :=
        sum_congr rfl (fun e _=>he e)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin]
  change (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n (fun y=>∫ t,f t y ∂μ) x v=_
  rw [h0]
  change (n.factorial:ℝ)⁻¹ • (∑ e : Equiv.Perm (Fin n),P n (v∘e)) = _
  rw [hSum,← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (by positivity : (n.factorial:ℝ)≠0) _

end
end ColdStartV13.ImplicitRowIntegralJet
