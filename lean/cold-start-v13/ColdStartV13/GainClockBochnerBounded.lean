import ColdStartV13.GainClockGaussianCutoff

/-! Gaussian Bochner with only first-order global envelopes.
The actual smooth clock fields need no bound on second derivatives
for the integrated second-clock estimate. -/
open Set Filter MeasureTheory Finset
open scoped Topology
namespace ColdStartV13.GainClockBochnerBounded
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.GainClockGaussianCutoff
open private partial_mul partial_contDiff adjoint_contDiff from ColdStartV13.GaussianSobolevGrowth
noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem sq_integral_cutoff_limit (f : ℕ→V ι→ℝ) (g B : V ι→ℝ)
    (hf : ∀ n, Continuous (f n))
    (hB : Integrable (fun w=>B w^2) (gaussian ι))
    (hAbs : ∀ n w, |f n w|≤B w) (hLoc : ∀ w, ∀ᶠ n in atTop, f n w=g w) :
    Tendsto (fun n=>∫ w,(f n w)^2 ∂gaussian ι) atTop (𝓝 (∫ w,(g w)^2 ∂gaussian ι)) := by
  apply tendsto_integral_of_dominated_convergence (fun w=>B w^2)
  · exact fun n=>((hf n).pow 2).aestronglyMeasurable
  · exact hB
  · exact fun n=>ae_of_all _ (fun w=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hAbs n w) 2)
  · refine ae_of_all _ (fun w=>Tendsto.congr' ?_ tendsto_const_nhds)
    filter_upwards [hLoc w] with n hn
    rw [hn]

set_option maxHeartbeats 1800000 in
/-- Dimension-free noncompact Gaussian Bochner inequality for C²
fields with bounded value and first partials. No global bound on
their second partials is imposed. The cutoff is removed by dominated
convergence after estimating *only* first partials. -/
theorem divergence_energy_le_bounded_first [DecidableEq ι] (U : ι→V ι→ℝ)
    (hU : ∀ i,ContDiff ℝ 2 (U i)) {A : ℝ} (hA : 0≤A)
    (h0 : ∀ i w,|U i w|≤A) (h1 : ∀ i j w,|partialD j (U i) w|≤A) :
    (∫ z,(divergence U z)^2 ∂gaussian ι) ≤
      (∑ i,∫ z,(U i z)^2 ∂gaussian ι) +
        ∑ i,∑ j,∫ z,(partialD j (U i) z)^2 ∂gaussian ι := by
  classical
  obtain ⟨χ,D,hD,hχ,hχB,hχLoc⟩ := gaussian_cutoff_family (ι:=ι)
  let p := gaussian ι
  let Vn := fun n (i : ι) (w : V ι)=>χ n w*U i w
  have hVn (n i) : ContDiff ℝ 2 (Vn n i) := (hχ n).1.mul (hU i)
  have hVS (n i) : HasCompactSupport (Vn n i) := (hχ n).2.mul_right
  have hLocal (w : V ι) : ∀ᶠ n in atTop, ∀ i : ι,Vn n i =ᶠ[𝓝 w] U i := by
    filter_upwards [hχLoc w] with n hn i
    filter_upwards [hn] with z hz
    simp [Vn,hz]
  have hA0 (n i w) : |Vn n i w|≤A := by
    rw [show Vn n i w=χ n w*U i w from rfl,abs_mul,abs_of_nonneg (hχB n w).1]
    exact (mul_le_mul (hχB n w).2.1 (h0 i w) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hA1 (n i j w) : |partialD j (Vn n i) w|≤A*(D+1) := by
    have hχD : |partialD j (χ n) w|≤D := by
      unfold partialD
      rw [← Real.norm_eq_abs]
      have h := (fderiv ℝ (χ n) w).le_opNorm (basisDir j)
      have hb : ‖basisDir j‖=1 := by simp [basisDir,EuclideanSpace.single,PiLp.norm_single]
      rw [hb,mul_one] at h
      exact h.trans (hχB n w).2.2
    change |partialD j (fun z=>χ n z*U i z) w|≤_
    rw [partial_mul ((hχ n).1.differentiable (by norm_num) w)
      ((hU i).differentiable (by norm_num) w)]
    calc
      _ ≤ |partialD j (χ n) w * U i w|+|χ n w * partialD j (U i) w| := abs_add_le _ _
      _ ≤ D*A+1*A := by
        rw [abs_mul,abs_mul,abs_of_nonneg (hχB n w).1]
        exact add_le_add (mul_le_mul hχD (h0 i w) (abs_nonneg _) hD)
          (mul_le_mul (hχB n w).2.1 (h1 i j w) (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  let B := (Fintype.card ι:ℝ)*A*(D+2)
  have hB : 0≤B := by dsimp [B]; positivity
  let b := fun w : V ι=>B*(1+‖w‖^2)
  have hbI : Integrable (fun w=>b w^2) p := by
    have hpg : PolyGrowth b := ⟨B,hB,1,fun w => by
      simp [b,abs_of_nonneg (show 0≤B*(1+‖w‖^2) by positivity)]⟩
    have hC : Continuous b := by fun_prop
    simpa only [pow_two] using (hpg.mul hpg).integrable (hC.mul hC).measurable
  have hDiv (n w) : |divergence (Vn n) w|≤b w := by
    have hi (i : ι) : |w i|≤1+‖w‖^2 := by
      have hx : |w i|≤‖w‖ :=
        PiLp.norm_apply_le w i
      exact hx.trans (by nlinarith [sq_nonneg (‖w‖-1)])
    unfold divergence adjoint
    calc
      _ ≤ ∑ i, |w i*Vn n i w-partialD i (Vn n i) w| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, A*(D+2)*(1+‖w‖^2) := by
        apply sum_le_sum
        intro i _
        have htriangle : |w i*Vn n i w-partialD i (Vn n i) w| ≤
            |w i*Vn n i w|+|partialD i (Vn n i) w| := by
          simpa only [sub_eq_add_neg,abs_neg] using
            abs_add_le (w i*Vn n i w) (-partialD i (Vn n i) w)
        exact htriangle.trans (by
          rw [abs_mul]
          have H := mul_le_mul (hi i) (hA0 n i w) (abs_nonneg _) (by positivity)
          nlinarith [hA1 n i i w,mul_nonneg hA (sq_nonneg ‖w‖),
            mul_nonneg (mul_nonneg hA hD) (sq_nonneg ‖w‖)])
      _ = _ := by simp [b,B,mul_assoc]
  have hUlim (i : ι) :
      Tendsto (fun n=>∫ w,(Vn n i w)^2 ∂p) atTop (𝓝 (∫ w,(U i w)^2 ∂p)) := by
    apply sq_integral_cutoff_limit (B:=fun _=>A)
    · exact fun n=>(hVn n i).continuous
    · exact integrable_const _
    · exact fun n w=>hA0 n i w
    · intro w
      filter_upwards [hLocal w] with n hn
      exact (hn i).eq_of_nhds
  have hVlim (i j : ι) :
      Tendsto (fun n=>∫ w,(partialD j (Vn n i) w)^2 ∂p) atTop
        (𝓝 (∫ w,(partialD j (U i) w)^2 ∂p)) := by
    apply sq_integral_cutoff_limit (B:=fun _=>A*(D+1))
    · exact fun n=>(partial_contDiff (k:=1) (hVn n i) j).continuous
    · exact integrable_const _
    · exact fun n w=>hA1 n i j w
    · intro w
      filter_upwards [hLocal w] with n hn
      exact congrArg (fun L : V ι→L[ℝ]ℝ=>L (basisDir j)) (hn i).fderiv_eq
  have hDlim : Tendsto (fun n=>∫ w,(divergence (Vn n) w)^2 ∂p) atTop
      (𝓝 (∫ w,(divergence U w)^2 ∂p)) := by
    apply sq_integral_cutoff_limit (B:=b)
    · intro n
      exact continuous_finsetSum _ (fun i _=>(adjoint_contDiff (k:=1) (hVn n i) i).continuous)
    · exact hbI
    · exact hDiv
    · intro w
      filter_upwards [hLocal w] with n hn
      unfold divergence adjoint
      apply sum_congr rfl
      intro i _
      rw [(hn i).eq_of_nhds]
      have H := congrArg (fun L : V ι→L[ℝ]ℝ=>L (basisDir i)) (hn i).fderiv_eq
      rw [show partialD i (Vn n i) w=partialD i (U i) w from H]
  apply le_of_tendsto_of_tendsto' hDlim
    ((tendsto_finsetSum _ (fun i _=>hUlim i)).add
      (tendsto_finsetSum _ (fun i _=>tendsto_finsetSum _ (fun j _=>hVlim i j))))
  exact fun n=>ColdStartV13.GaussianSobolev.divergence_energy_le _ (hVn n) (hVS n)

end
end ColdStartV13.GainClockBochnerBounded
