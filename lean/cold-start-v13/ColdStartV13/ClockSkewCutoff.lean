import ColdStartV13.ClockWeightedSkew
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Tail removal for weighted skew: only the score work and value-times-
velocity need be integrable. No polynomial bound on the second jet of
the logarithmic determinant is inserted as a hypothesis. -/
namespace ColdStartV13.ClockSkewCutoff
open MeasureTheory Filter Set
open ColdStartV13.ClockWeightedDivergence ColdStartV13.ClockWeightedSkew
open scoped ContDiff NNReal Topology
noncomputable section
variable {B ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B] [Fintype ι]

omit [MeasurableSpace B] [BorelSpace B] in
private theorem clock_cutoff :
    ∃ (χ : ℕ→B→ℝ) (C : ℝ), 0≤C ∧ (∀ n,ContDiff ℝ 2 (χ n)) ∧
      (∀ n,HasCompactSupport (χ n)) ∧ (∀ n x,‖χ n x‖≤1) ∧
      (∀ n x,‖fderiv ℝ (χ n) x‖≤C/((n:ℝ)+1)) ∧
      (∀ x,Tendsto (fun n => χ n x) atTop (𝓝 1)) := by
  let b : ContDiffBump (0:B) := ⟨1,2,zero_lt_one,by norm_num⟩
  let s := fun n : ℕ => 1/((n:ℝ)+1)
  have hs (n : ℕ) : 0<s n := by unfold s; positivity
  have hs₀ : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let χ := fun n : ℕ => fun x : B => b (s n • x)
  have hc (n : ℕ) : ContDiff ℝ 2 (χ n) := b.contDiff.comp (contDiff_const.smul contDiff_id)
  have hcc (n : ℕ) : HasCompactSupport (χ n) := b.hasCompactSupport.comp_smul (hs n).ne'
  obtain ⟨C,hC⟩ := (b.contDiff (n:=1)).lipschitzWith_of_hasCompactSupport b.hasCompactSupport one_ne_zero
  let k : ℕ→ℝ≥0 := fun n => ⟨s n,(hs n).le⟩
  have hχLip (n : ℕ) : LipschitzWith (C*k n) (χ n) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_mul]
    have hh := hC.norm_sub_le (s n • x) (s n • y)
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hs n).le] at hh
    change ‖b (s n • x)-b (s n • y)‖≤((C:ℝ)*s n)*‖x-y‖
    simpa only [mul_assoc] using hh
  refine ⟨χ,C,C.coe_nonneg,hc,hcc,?_,?_,?_⟩
  · intro n x
    rw [Real.norm_of_nonneg (b.nonneg' _)]
    exact b.le_one
  · intro n x
    have h := norm_fderiv_le_of_lipschitz ℝ (hχLip n) (x₀:=x)
    change ‖fderiv ℝ (χ n) x‖≤(C:ℝ)*s n at h
    simpa only [s,mul_one_div] using h
  · intro x
    have h := b.continuous.continuousAt.tendsto.comp (hs₀.smul (tendsto_const_nhds (x:=x)))
    have hb : b (0:B)=1 := b.one_of_mem_closedBall (by simp [b])
    simpa only [Function.comp_def,χ,zero_smul,hb] using h

omit [Fintype ι] in
private theorem compact_flux_data (μ : Measure B) [IsFiniteMeasure μ]
    (b : Module.Basis ι ℝ B) {K : B→B→L[ℝ]B} (hK : ContDiff ℝ 1 K) {φ : B→ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (i : ι) :
    MemLp (flux b K φ i) 2 μ ∧
      Integrable (fun z => fderiv ℝ (flux b K φ i) z (b i)) μ := by
  have hF : ContDiff ℝ 1 (flux b K φ i) :=
    (hφ.fderiv_right (m:=1) (by norm_num)).clm_apply (hK.clm_apply contDiff_const)
  have hFs : HasCompactSupport (flux b K φ i) := by
    refine HasCompactSupport.of_support_subset_isCompact (hφc.fderiv (𝕜:=ℝ)) ?_
    intro z hz
    by_contra! hz'
    exact hz (by unfold flux; rw [image_eq_zero_of_notMem_tsupport hz',zero_apply])
  exact ⟨hF.continuous.memLp_of_hasCompactSupport hFs,
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hFs.fderiv_apply (𝕜:=ℝ) (b i))⟩

set_option maxHeartbeats 1400000 in
theorem skew_stationary_with_first_work (base : Measure B) [base.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ B) (U : B→ℝ) (K : B→B→L[ℝ]B) (ψ : B→ℝ)
    (hU : ContDiff ℝ 1 U) (hK : ContDiff ℝ 1 K) (hψ : ContDiff ℝ 2 ψ)
    (hZ : Integrable (fun z => Real.exp (-U z)) base)
    (hSk : ∀ z i j, b.coord i (K z (b j)) = -b.coord j (K z (b i)))
    (hS : MemLp (fderiv ℝ U) 2 (law base U))
    (hV₀ : Integrable (fun x => ‖ψ x‖*‖skewVelocity b U K x‖) (law base U))
    (hV₁ : Integrable (fun x => ‖fderiv ℝ ψ x‖*‖skewVelocity b U K x‖) (law base U)) :
    Integrable (fun x => fderiv ℝ ψ x (skewVelocity b U K x)) (law base U) ∧
      (∫ x, fderiv ℝ ψ x (skewVelocity b U K x) ∂law base U) = 0 := by
  let μ := law base U
  let V := skewVelocity b U K
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  have hVc : Continuous V := by
    unfold V skewVelocity
    exact continuous_finsetSum _ fun i _ =>
      (((hU.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
        (hK.continuous.clm_apply continuous_const)).sub
        (((hK.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const)
  have hI : Integrable (fun x => fderiv ℝ ψ x (V x)) μ :=
    hV₁.mono' (((hψ.continuous_fderiv (by norm_num)).clm_apply hVc).aestronglyMeasurable)
      (Eventually.of_forall fun x => (fderiv ℝ ψ x).le_opNorm (V x))
  refine ⟨hI,?_⟩
  obtain ⟨χ,C,hC,hc,hcc,hb,hd,hχ⟩ := clock_cutoff (B:=B)
  let W := fun n x => fderiv ℝ (χ n*ψ) x (V x)
  have hZero (n : ℕ) : (∫ x,W n x ∂μ)=0 := by
    have hcut := (hc n).mul hψ
    have hcutS : HasCompactSupport (χ n*ψ) := (hcc n).mul_right
    exact (skew_stationary_gibbs base b U K (χ n*ψ) (hU.differentiable one_ne_zero)
      (hK.differentiable one_ne_zero) hcut hZ hSk hS
      (fun i => (compact_flux_data μ b hK hcut hcutS i).1)
      (fun i => (compact_flux_data μ b hK hcut hcutS i).2)).2
  have he (n : ℕ) (x : B) : W n x = χ n x * fderiv ℝ ψ x (V x) +
      ψ x * fderiv ℝ (χ n) x (V x) := by
    have h := (((hc n).differentiable (by norm_num) x).hasFDerivAt.mul
      ((hψ.differentiable (by norm_num) x).hasFDerivAt)).fderiv
    unfold W
    rw [h]
    simp only [add_apply,smul_apply,smul_eq_mul]
  have hDb (n : ℕ) (x : B) : ‖fderiv ℝ (χ n) x‖≤C := by
    refine (hd n x).trans ((div_le_iff₀ (by positivity)).2 ?_)
    nlinarith only [mul_nonneg hC (Nat.cast_nonneg n)]
  have hLim : Tendsto (fun n => ∫ x,W n x ∂μ) atTop (𝓝 (∫ x,fderiv ℝ ψ x (V x) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖fderiv ℝ ψ x‖*‖V x‖+C*(‖ψ x‖*‖V x‖)) ?_ ?_ (hV₁.add (hV₀.const_mul C)) ?_
    · exact Eventually.of_forall fun n => (((((hc n).mul hψ).continuous_fderiv (by norm_num)).clm_apply hVc).aestronglyMeasurable)
    · refine Eventually.of_forall fun n => Eventually.of_forall fun x => ?_
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      have h1 := (mul_le_of_le_one_left (norm_nonneg (fderiv ℝ ψ x (V x))) (hb n x)).trans
        ((fderiv ℝ ψ x).le_opNorm (V x))
      have hh := ((fderiv ℝ (χ n) x).le_opNorm (V x)).trans
        (mul_le_mul_of_nonneg_right (hDb n x) (norm_nonneg _))
      have h2 := (mul_le_mul_of_nonneg_left hh (norm_nonneg (ψ x))).trans_eq
        (show ‖ψ x‖*(C*‖V x‖)=C*(‖ψ x‖*‖V x‖) by ring)
      exact add_le_add h1 h2
    · refine Eventually.of_forall fun x => ?_
      simp_rw [he]
      have hzero : Tendsto (fun n => fderiv ℝ (χ n) x (V x)) atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        apply squeeze_zero (fun _ => norm_nonneg _) (fun n =>
          ((fderiv ℝ (χ n) x).le_opNorm (V x)).trans
            (mul_le_mul_of_nonneg_right (hd n x) (norm_nonneg _)))
        have hs : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [mul_one_div,mul_zero,zero_mul] using (hs.const_mul C).mul_const ‖V x‖
      simpa only [one_mul,mul_zero,add_zero] using ((hχ x).mul_const _).add (hzero.const_mul (ψ x))
  simp_rw [hZero] at hLim
  exact tendsto_nhds_unique hLim tendsto_const_nhds

end
end ColdStartV13.ClockSkewCutoff
