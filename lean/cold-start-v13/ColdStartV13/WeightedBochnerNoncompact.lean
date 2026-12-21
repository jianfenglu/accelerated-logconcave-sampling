import ColdStartV13.WeightedRowBochner
import ColdStartV13.WeightedSobolevCutoff

open MeasureTheory Set Filter InnerProductSpace Finset
open scoped ENNReal Topology
open ColdStartV13.GaussianGibbsIBP
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.WeightedRowBochner
open private partial_contDiff partial_mul from ColdStartV13.GaussianSobolev
open private χ χ_smooth χ_support χ_mem χ_bound χ_approx from ColdStartV13.WeightedSobolevCutoff

namespace ColdStartV13.WeightedBochnerNoncompact

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1300000 in
/-- Weighted Bochner for C² fields with bounded rows and first derivatives.
The potential has bounded coordinate Hessian and square-integrable score.
All three integrands converge by smooth-cutoff domination. -/
theorem weighted_row_bochner_noncompact (W : V ι → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V ι)))
    (U : ι → V ι → ℝ) (hU : ∀ i, ContDiff ℝ 2 (U i))
    (hScore : ∀ i, MemLp (partialD i W) 2 (gibbs W))
    {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ i z, ‖U i z‖ ≤ B)
    (h1 : ∀ i j z, ‖partialD j (U i) z‖ ≤ B)
    (h2 : ∀ i j z, ‖partialD i (partialD j W) z‖ ≤ B) :
    (∫ z, (divergence W U z)^2 ∂gibbs W) ≤
      (∑ i, ∑ j, ∫ z, U i z*(partialD i (partialD j W) z*U j z) ∂gibbs W) +
      ∑ i, ∑ j, ∫ z, (partialD j (U i) z)^2 ∂gibbs W := by
  let p := gibbs W
  let : IsProbabilityMeasure p := isProbabilityMeasure_tilted hZ
  let C : ℕ → V ι → ℝ := χ
  let T : ℕ → ι → V ι → ℝ := fun n i z => C n z * U i z
  obtain ⟨K,hK,hKb⟩ := χ_bound (E:=V ι)
  have hT (n : ℕ) (i : ι) : ContDiff ℝ 2 (T n i) :=
    ((χ_smooth n).of_le (by simp)).mul (hU i)
  have hTc (n : ℕ) (i : ι) : HasCompactSupport (T n i) := (χ_support n).mul_right
  have hC0 (n : ℕ) (z : V ι) : ‖C n z‖ ≤ 1 := by
    have h := χ_mem n z
    change 0 ≤ C n z ∧ C n z ≤ 1 at h
    simpa only [Real.norm_of_nonneg h.1] using h.2
  have hCD (n : ℕ) (i : ι) (z : V ι) : ‖partialD i (C n) z‖ ≤ K := by
    unfold partialD
    have hb : ‖basisDir i‖ = 1 := by simp [basisDir]
    exact ((fderiv ℝ (C n) z).le_opNorm _).trans (by rw [hb,mul_one]; exact hKb n z)
  have hT0 (n : ℕ) (i : ι) (z : V ι) : ‖T n i z‖ ≤ B := by
    change ‖C n z * U i z‖ ≤ B
    rw [norm_mul]
    exact (mul_le_mul (hC0 n z) (h0 i z) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
  let L := B*(K+1)
  have hL : 0 ≤ L := mul_nonneg hB (by linarith)
  have hProd (n : ℕ) (i j : ι) (z : V ι) :
      partialD j (T n i) z = partialD j (C n) z * U i z + C n z * partialD j (U i) z := by
    exact partial_mul ((χ_smooth n).differentiable (by simp) z)
      ((hU i).differentiable (by norm_num) z) j
  have hT1 (n : ℕ) (i j : ι) (z : V ι) : ‖partialD j (T n i) z‖ ≤ L := by
    rw [hProd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    calc _ ≤ K*B + 1*B := add_le_add
          (mul_le_mul (hCD n j z) (h0 i z) (norm_nonneg _) hK.le)
          (mul_le_mul (hC0 n z) (h1 i j z) (norm_nonneg _) zero_le_one)
      _ = L := by dsimp [L]; ring
  have hEventually (z : V ι) : ∀ᶠ n in atTop, (∀ i, T n i z = U i z) ∧
      (∀ i j, partialD j (T n i) z = partialD j (U i) z) := by
    filter_upwards [χ_approx z] with n hn
    have hcz : C n z = 1 := hn.1
    have hcd (j : ι) : partialD j (C n) z = 0 := by
      change fderiv ℝ (C n) z (basisDir j) = 0
      rw [show fderiv ℝ (C n) z = 0 from hn.2,zero_apply]
    exact ⟨fun i => by simp [T,hcz], fun i j => by rw [hProd,hcz,hcd,zero_mul,zero_add,one_mul]⟩
  let D := fun z : V ι => ∑ i, (B * ‖partialD i W z‖ + L)
  have hD : MemLp D 2 p :=
    memLp_finsetSum univ (fun i _ => ((hScore i).norm.const_mul B).add (memLp_const L))
  have hDpos (z : V ι) : 0 ≤ D z :=
    sum_nonneg (fun i _ => add_nonneg (mul_nonneg hB (norm_nonneg _)) hL)
  have hDiv (n : ℕ) (z : V ι) : ‖divergence W (T n) z‖ ≤ D z := by
    apply (norm_sum_le univ _).trans
    apply sum_le_sum
    intro i _
    unfold adjoint
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add
      (by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hT0 n i z) (norm_nonneg _))
      (hT1 n i i z)
  have hLHS : Tendsto (fun n => ∫ z, (divergence W (T n) z)^2 ∂p) atTop
      (𝓝 (∫ z, (divergence W U z)^2 ∂p)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => D z^2)
    · intro n
      have hA (i : ι) : Continuous (adjoint W i (T n i)) :=
        (((partial_contDiff (k:=1) hW i).continuous).mul (hT n i).continuous).sub
          ((partial_contDiff (k:=1) (hT n i) i).continuous)
      exact ((continuous_finsetSum univ (fun i _ => hA i)).pow 2).aestronglyMeasurable
    · have hb := (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD
      simpa only [Real.norm_of_nonneg (hDpos _)] using hb
    · intro n
      exact ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hn := hDiv n z
        rw [Real.norm_eq_abs] at hn
        nlinarith [sq_abs (divergence W (T n) z),mul_nonneg
          (sub_nonneg.mpr hn) (add_nonneg (hDpos z) (abs_nonneg (divergence W (T n) z)))]
    · exact ae_of_all _ fun z => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hEventually z] with n hn
        unfold divergence adjoint
        simp only [hn.1,hn.2]
  have hHessTerm (i j : ι) : Tendsto
      (fun n => ∫ z, T n i z*(partialD i (partialD j W) z*T n j z) ∂p) atTop
      (𝓝 (∫ z, U i z*(partialD i (partialD j W) z*U j z) ∂p)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => B*(B*B))
    · intro n
      have hWW : Continuous (partialD i (partialD j W)) :=
        (partial_contDiff (k:=0) (partial_contDiff (k:=1) hW j) i).continuous
      exact ((hT n i).continuous.mul (hWW.mul (hT n j).continuous)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun z => by
        calc _ = ‖T n i z‖ * (‖partialD i (partialD j W) z‖ * ‖T n j z‖) :=
              (norm_mul _ _).trans (congrArg (‖T n i z‖ * ·) (norm_mul _ _))
          _ ≤ B * (B * B) := mul_le_mul (hT0 n i z)
            (mul_le_mul (h2 i j z) (hT0 n j z) (norm_nonneg _) hB) (by positivity) hB
    · exact ae_of_all _ fun z => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hEventually z] with n hn
        simp only [hn.1]
  have hDerTerm (i j : ι) : Tendsto
      (fun n => ∫ z, (partialD j (T n i) z)^2 ∂p) atTop
      (𝓝 (∫ z, (partialD j (U i) z)^2 ∂p)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => L^2)
    · intro n
      exact (((partial_contDiff (k:=1) (hT n i) j).continuous).pow 2).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hn := hT1 n i j z
        rw [Real.norm_eq_abs] at hn
        nlinarith [sq_abs (partialD j (T n i) z),mul_nonneg
          (sub_nonneg.mpr hn) (add_nonneg hL (abs_nonneg (partialD j (T n i) z)))]
    · exact ae_of_all _ fun z => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hEventually z] with n hn
        simp only [hn.2]
  apply le_of_tendsto_of_tendsto hLHS
    ((tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => hHessTerm i j))).add
      (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => hDerTerm i j))))
  exact Eventually.of_forall fun n => weighted_row_bochner_le W hW hZ (T n) (hT n) (hTc n)

end
end ColdStartV13.WeightedBochnerNoncompact
