import ColdStartV13.GaussianSobolevGrowth
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A scaled master bump for Gaussian Bochner cutoff arguments. -/
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff
namespace ColdStartV13.GainClockGaussianCutoff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- C² compact cutoffs, equal to one locally at each fixed point for
all sufficiently large indices. The first derivative is uniformly
bounded, with no assertion about any derivative of a source field. -/
theorem gaussian_cutoff_family :
    ∃ χ : ℕ→V ι→ℝ, ∃ D≥(0:ℝ),
      (∀ n, ContDiff ℝ 2 (χ n) ∧ HasCompactSupport (χ n)) ∧
      (∀ n w, 0≤χ n w ∧ χ n w≤1 ∧ ‖fderiv ℝ (χ n) w‖≤D) ∧
      ∀ w, ∀ᶠ n : ℕ in atTop, χ n =ᶠ[𝓝 w] fun _=>1 := by
  let b : ContDiffBump (0 : V ι) := ⟨1,2,by norm_num,by norm_num⟩
  let r := fun n : ℕ => (n:ℝ)+1
  let χ := fun n : ℕ => fun w : V ι=>b ((r n)⁻¹ • w)
  have hr (n : ℕ) : 0<r n := by dsimp[r]; positivity
  have hr1 (n : ℕ) : 1≤r n := by
    dsimp [r]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨D,hD,hBound⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv b.contDiff 1
  have hB (w : V ι) : ‖fderiv ℝ b w‖≤D := by
    rw [← norm_iteratedFDeriv_one]
    exact hBound 1 le_rfl w
  let L := fun n => (r n)⁻¹ • ContinuousLinearMap.id ℝ (V ι)
  refine ⟨χ,D,hD,fun n=>?_,fun n w=>?_,fun w=>?_⟩
  · exact ⟨b.contDiff.comp (L n).contDiff,b.hasCompactSupport.comp_smul (inv_ne_zero (hr n).ne')⟩
  · refine ⟨b.nonneg,b.le_one,?_⟩
    have hb : HasFDerivAt b (fderiv ℝ b (L n w)) (L n w) :=
      (b.contDiff.differentiable (show (1:WithTop ℕ∞) ≠ 0 by norm_num) _).hasFDerivAt
    have hχ := hb.comp w (L n).hasFDerivAt
    change HasFDerivAt (χ n) _ w at hχ
    rw [hχ.fderiv]
    have hL : ‖L n‖≤1 := by
      dsimp [L]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hr n).le)]
      exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (inv_nonneg.mpr (hr n).le)).trans
        (by rw [mul_one]; exact inv_le_one_of_one_le₀ (hr1 n))
    exact ((fderiv ℝ b (L n w)).opNorm_comp_le _).trans
      ((mul_le_mul (hB _) hL (norm_nonneg _) hD).trans_eq (mul_one _))
  · obtain ⟨n,hn⟩ := exists_nat_gt ‖w‖
    filter_upwards [eventually_ge_atTop n] with m hm
    have hm' : ‖w‖<r m := hn.trans_le (by
      dsimp [r]
      have hnm : (n:ℝ)≤m := by exact_mod_cast hm
      linarith)
    have hN : Metric.ball (0 : V ι) (r m) ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds (by
      simpa [Metric.mem_ball,dist_zero_right] using hm')
    filter_upwards [hN] with y hy
    apply b.one_of_mem_closedBall
    have hym : ‖y‖≤r m := (show ‖y‖<r m by simpa [Metric.mem_ball,dist_zero_right] using hy).le
    change dist ((r m)⁻¹ • y) 0≤1
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hr m).le)]
    exact (mul_le_mul_of_nonneg_left hym (inv_nonneg.mpr (hr m).le)).trans_eq
      (inv_mul_cancel₀ (hr m).ne')

end
end ColdStartV13.GainClockGaussianCutoff
