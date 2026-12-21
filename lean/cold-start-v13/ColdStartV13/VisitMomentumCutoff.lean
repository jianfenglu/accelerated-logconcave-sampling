import ColdStartV13.VisitMomentumPair
import ColdStartV13.WeightedSobolevCutoff

/-! Remove compact support from the actual conditional momentum test,
with explicit finite energies and an integrable test observable. -/
namespace ColdStartV13.VisitMomentumCutoff
open MeasureTheory ProbabilityTheory Filter Set Real Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.GaussianGibbsIBP ColdStartV13.VisitMomentumForm
open scoped RealInnerProductSpace Topology ContDiff
open private partial_mul partial_contDiff from ColdStartV13.GaussianSobolev
open private χ χ_smooth χ_support χ_mem χ_approx χ_bound from ColdStartV13.WeightedSobolevCutoff
open private qEntry_continuous from ColdStartV13.VisitMomentumPair
noncomputable section

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

private def cut (R : A → I → V I → ℝ) (n : ℕ) (k : A) (i : I) (x : V I) := χ n x * R k i x

omit [DecidableEq I] in
private theorem rowSquare_cut (R : A → I → V I → ℝ) (n : ℕ) (x : V I) :
    rowSquare (cut R n) x = (χ n x)^2 * rowSquare R x := by
  unfold cut rowSquare
  simp_rw [mul_pow,mul_sum]

private theorem momentumQTest_cut (W : V I → ℝ) (R : A → I → V I → ℝ) (n : ℕ) (x : V I) :
    momentumQTest W (cut R n) x = (χ n x)^2 * momentumQTest W R x := by
  unfold cut momentumQTest
  simp_rw [mul_sum]
  refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => ?_)))
  ring

private theorem row_deriv_dom {R : A → I → V I → ℝ}
    (hR : ∀ k i, ContDiff ℝ 2 (R k i)) {C : ℝ} (_hC : 0 ≤ C)
    (hCb : ∀ (n : ℕ) (x : V I), ‖fderiv ℝ (χ n) x‖ ≤ C) (n : ℕ) (x : V I) :
    rowDerivSquare (cut R n) x ≤ 2*rowDerivSquare R x+
      (2*C^2)*(Fintype.card I:ℝ)*rowSquare R x := by
  have hj (j : I) : |partialD j (χ n) x| ≤ C := by
    have hb : ‖basisDir j‖ = 1 := by simp [basisDir]
    have h := (fderiv ℝ (χ n) x).le_opNorm (basisDir j)
    rw [hb,mul_one,Real.norm_eq_abs] at h
    exact h.trans (hCb n x)
  have hχ := χ_mem n x
  have hB (k : A) (i j : I) :
      (partialD j (cut R n k i) x)^2 ≤
        2*(partialD j (R k i) x)^2+2*C^2*(R k i x)^2 := by
    unfold cut
    rw [partial_mul ((χ_smooth n).differentiable (by simp) x)
      ((hR k i).differentiable (by decide) x)]
    have hχ' : (χ n x)^2 ≤ 1 := by nlinarith [hχ.1,hχ.2,mul_nonneg hχ.1 (sub_nonneg.mpr hχ.2)]
    have hJ := pow_le_pow_left₀ (abs_nonneg _) (hj j) 2
    rw [sq_abs] at hJ
    have h1 := mul_le_mul_of_nonneg_right hJ (sq_nonneg (R k i x))
    have h2 := mul_le_mul_of_nonneg_right hχ' (sq_nonneg (partialD j (R k i) x))
    calc
      _ ≤ 2*(partialD j (χ n) x*R k i x)^2+
          2*(χ n x*partialD j (R k i) x)^2 := by
        nlinarith [sq_nonneg (partialD j (χ n) x*R k i x-χ n x*partialD j (R k i) x)]
      _ ≤ _ := by rw [mul_pow,mul_pow]; nlinarith
  unfold rowSquare rowDerivSquare
  simp_rw [mul_sum]
  simp only [sum_add_distrib.symm]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∑ j:I, (2*(partialD j (R k i) x)^2 + 2*C^2*(R k i x)^2) :=
      sum_le_sum (fun j _ => hB k i j)
    _ = _ := by
      simp only [sum_add_distrib, sum_const,card_univ,nsmul_eq_mul]
      ring

set_option maxHeartbeats 600000 in
theorem conditional_momentum_form_noncompact (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => exp (-W x)) (volume : Measure (V I)))
    (R : A → I → V I → ℝ) (hR : ∀ k i, ContDiff ℝ 2 (R k i))
    (hQ : Integrable (momentumQTest W R) (gibbs W))
    (hF : Integrable (rowSquare R) (gibbs W))
    (hD : Integrable (rowDerivSquare R) (gibbs W)) :
    (∫ x, momentumQTest W R x ∂gibbs W) ≤
      (∫ x, rowSquare R x ∂gibbs W)+(∫ x, rowDerivSquare R x ∂gibbs W) := by
  let μ := gibbs W
  obtain ⟨C,hC,hCb⟩ := χ_bound (E:=V I)
  have hh (n : ℕ) (k : A) (i : I) : ContDiff ℝ 2 (cut R n k i) :=
    ((χ_smooth n).of_le (by norm_num : (2:WithTop ℕ∞) ≤ ∞)).mul (hR k i)
  have hc (n : ℕ) (k : A) (i : I) : HasCompactSupport (cut R n k i) := (χ_support n).mul_right
  have hcoef (n : ℕ) (x : V I) : 0 ≤ (χ n x)^2 ∧ (χ n x)^2 ≤ 1 := by
    have hv := χ_mem n x
    exact ⟨sq_nonneg _,by nlinarith [hv.1,hv.2,mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]⟩
  have hR2 (x : V I) : ∀ᶠ n in atTop, ∀ k i, cut R n k i x = R k i x ∧
      ∀ j, partialD j (cut R n k i) x = partialD j (R k i) x := by
    filter_upwards [χ_approx x] with n hn k i
    refine ⟨by simp [cut,hn.1],fun j => ?_⟩
    unfold cut
    rw [partial_mul ((χ_smooth n).differentiable (by simp) x)
      ((hR k i).differentiable (by decide) x)]
    unfold partialD at *
    rw [hn.1,hn.2]
    simp
  have hQT : Tendsto (fun n => ∫ x, momentumQTest W (cut R n) x ∂μ) atTop
      (𝓝 (∫ x, momentumQTest W R x ∂μ)) := by
    simp_rw [momentumQTest_cut]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖momentumQTest W R x‖) ?_ hQ.norm ?_ ?_
    · intro n
      exact (((χ_smooth n).continuous.pow 2).aestronglyMeasurable.mul hQ.aestronglyMeasurable)
    · intro n
      exact ae_of_all _ (fun x => by rw [norm_mul,Real.norm_of_nonneg (hcoef n x).1]
                                     exact mul_le_of_le_one_left (norm_nonneg _) (hcoef n x).2)
    · exact ae_of_all _ (fun x => tendsto_const_nhds.congr' ((χ_approx x).mono (fun n hn => by simp [hn.1])))
  have hFT : Tendsto (fun n => ∫ x, rowSquare (cut R n) x ∂μ) atTop
      (𝓝 (∫ x, rowSquare R x ∂μ)) := by
    simp_rw [rowSquare_cut]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖rowSquare R x‖) ?_ hF.norm ?_ ?_
    · intro n
      exact (((χ_smooth n).continuous.pow 2).aestronglyMeasurable.mul hF.aestronglyMeasurable)
    · intro n
      exact ae_of_all _ (fun x => by rw [norm_mul,Real.norm_of_nonneg (hcoef n x).1]
                                     exact mul_le_of_le_one_left (norm_nonneg _) (hcoef n x).2)
    · exact ae_of_all _ (fun x => tendsto_const_nhds.congr' ((χ_approx x).mono (fun n hn => by simp [hn.1])))
  let B := fun x => 2*rowDerivSquare R x+(2*C^2)*(Fintype.card I:ℝ)*rowSquare R x
  have hBI : Integrable B μ := (hD.const_mul 2).add (hF.const_mul _)
  have hDT : Tendsto (fun n => ∫ x, rowDerivSquare (cut R n) x ∂μ) atTop
      (𝓝 (∫ x, rowDerivSquare R x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence B ?_ hBI ?_ ?_
    · intro n
      exact (continuous_finsetSum univ fun k _ => continuous_finsetSum univ fun i _ =>
        continuous_finsetSum univ fun j _ => ((partial_contDiff (k:=1) (hh n k i) j).continuous.pow 2)).aestronglyMeasurable
    · intro n
      exact ae_of_all _ fun x => by
        have hn : 0 ≤ rowDerivSquare (cut R n) x := by
          unfold rowDerivSquare
          exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))
        rw [Real.norm_of_nonneg hn]
        exact row_deriv_dom hR hC.le hCb n x
    · exact ae_of_all _ fun x => tendsto_const_nhds.congr' ((hR2 x).mono (fun n hn => by
        unfold rowDerivSquare
        exact sum_congr rfl (fun k _ => sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by
          rw [(hn k i).2 j])))))
  exact le_of_tendsto_of_tendsto' hQT (hFT.add hDT)
    (fun n => conditional_momentum_form_compact W hW hZ (cut R n) (hh n) (hc n))

end
end ColdStartV13.VisitMomentumCutoff
