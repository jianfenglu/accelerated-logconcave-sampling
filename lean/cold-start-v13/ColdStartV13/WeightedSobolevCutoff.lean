import ColdStartV13.SobolevConvolutionL2

/-!
# Removing a compact-support restriction on the weighted weak derivative

An expanding smooth cutoff preserves the distributional product rule.
The actual errors of function and derivative converge strongly in L²
over the given weight measure, without any tail assumption beyond energy.
-/

namespace ColdStartV13.WeightedSobolevCutoff

open MeasureTheory Filter Set
open ColdStartV13.WeakSquareRootMollifier ColdStartV13.SobolevConvolutionL2
open AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "H" => E →L[ℝ] ℝ

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem energy_tendsto_zero_of_domination {F : Type*} [NormedAddCommGroup F]
    {μ : Measure E} {u : ℕ → E → F} {B : E → ℝ} (hB : Integrable B μ)
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖^2 ≤ B x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 0)) :
    Tendsto (fun n => energy μ (u n)) atTop (𝓝 0) := by
  have hB' (n : ℕ) : Integrable (fun x => ‖u n x‖^2) μ :=
    hB.mono' ((hu n).norm.pow 2) ((hb n).mono fun x hx => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx)
  have hI : Tendsto (fun n => ∫ x, ‖u n x‖^2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ]
    apply tendsto_integral_of_dominated_convergence B (fun n => (hu n).norm.pow 2) hB
    · intro n
      exact (hb n).mono fun x hx => by
        change ‖‖u n x‖^2‖ ≤ B x
        rwa [Real.norm_of_nonneg (sq_nonneg _)]
    · exact ht.mono fun x hx => by
        change Tendsto (fun n => ‖u n x‖^2) atTop (𝓝 0)
        simpa only [norm_zero,zero_pow (by norm_num : 2 ≠ 0)] using hx.norm.pow 2
  have hE (n : ℕ) : energy μ (u n) = ENNReal.ofReal (∫ x, ‖u n x‖^2 ∂μ) := by
    exact (ofReal_integral_eq_lintegral_ofReal (hB' n)
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  simp_rw [hE]
  have h0 : Tendsto ENNReal.ofReal (𝓝 (0:ℝ)) (𝓝 (0:ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto
  change Tendsto (ENNReal.ofReal ∘ (fun n => ∫ x, ‖u n x‖^2 ∂μ)) atTop (𝓝 0)
  exact h0.comp hI


private def χ (n : ℕ) : E → ℝ := radialSmoothCutoff ((n:ℝ)+1)
private def F (f : E → ℝ) (n : ℕ) (x : E) := χ n x*f x
private def G (f : E → ℝ) (D : E → H) (n : ℕ) (x : E) :=
  χ n x • D x + f x • fderiv ℝ (χ n) x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem χ_smooth (n : ℕ) : ContDiff ℝ ∞ (χ n : E → ℝ) :=
  radialSmoothCutoff_contDiff (by positivity)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem χ_support (n : ℕ) : HasCompactSupport (χ n : E → ℝ) :=
  radialSmoothCutoff_hasCompactSupport (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem χ_mem (n : ℕ) (x : E) : χ n x ∈ Icc (0:ℝ) 1 :=
  radialSmoothCutoff_mem_Icc ((n:ℝ)+1) x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem χ_bound : ∃ C > (0:ℝ), ∀ (n : ℕ) (x : E), ‖fderiv ℝ (χ n) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := radialSmoothCutoff_fderiv_bound (E:=E)
  exact ⟨C,hC,fun n x => (h ((n:ℝ)+1) (by positivity) x).trans
    (div_le_self hC.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem χ_approx (x : E) :
    ∀ᶠ n in atTop, χ n x = 1 ∧ fderiv ℝ (χ n) x = 0 := by
  have hRt : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hh : ∀ᶠ n : ℕ in atTop, ‖x‖ < (n:ℝ)+1 := hRt.eventually (eventually_gt_atTop ‖x‖)
  filter_upwards [hh] with n hn
  have hne : ∀ᶠ z : E in 𝓝 x, ‖z‖ < (n:ℝ)+1 :=
    (continuous_norm.continuousAt (x := x)).eventually (gt_mem_nhds hn)
  have hχ : (χ n) =ᶠ[𝓝 x] fun _ => (1:ℝ) :=
    hne.mono (fun z hz => radialSmoothCutoff_eq_one_of_norm_le (by positivity) hz.le)
  exact ⟨hχ.eq_of_nhds,hχ.fderiv_eq.trans (hasFDerivAt_const (1:ℝ) x).fderiv⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem χ_diff_bound (n : ℕ) (x : E) : ‖χ n x-1‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (χ_mem n x).2)]
  linarith [(χ_mem n x).1]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem G_diff {f : E → ℝ} {D : E → H} (n : ℕ) (x : E) :
    G f D n x - D x = (χ n x-1) • D x + f x • fderiv ℝ (χ n) x := by
  unfold G
  have he : (χ n x-1) • D x = χ n x • D x-D x := by
    exact (sub_smul (χ n x) (1:ℝ) (D x)).trans (by rw [one_smul])
  rw [he]
  abel

omit [FiniteDimensional ℝ E] in
private theorem cutoff_F_mem {μ : Measure E} {f : E → ℝ} (hf : MemLp f 2 μ) (n : ℕ) :
    MemLp (F f n) 2 μ := by
  refine hf.norm.mono' ((χ_smooth n).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by
    change ‖χ n x * f x‖ ≤ ‖f x‖
    rw [norm_mul,Real.norm_of_nonneg (χ_mem n x).1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (χ_mem n x).2 (norm_nonneg (f x))

private theorem cutoff_G_mem {μ : Measure E} {f : E → ℝ} {D : E → H}
    (hf : MemLp f 2 μ) (hD : MemLp D 2 μ) (n : ℕ) : MemLp (G f D n) 2 μ := by
  obtain ⟨C,_,hC⟩ := χ_bound (E := E)
  have hχn : AEStronglyMeasurable (χ n : E → ℝ) μ :=
    (χ_smooth n).continuous.aestronglyMeasurable
  have hχd : AEStronglyMeasurable (fderiv ℝ (χ n)) μ :=
    ((χ_smooth n).continuous_fderiv (by simp)).aestronglyMeasurable
  refine (hD.norm.add (hf.norm.const_mul C)).mono'
    ((hχn.smul hD.aestronglyMeasurable).add (hf.aestronglyMeasurable.smul hχd)) ?_
  exact Eventually.of_forall fun x => by
    change ‖χ n x • D x + f x • fderiv ℝ (χ n) x‖ ≤ ‖D x‖ + C*‖f x‖
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_of_nonneg (χ_mem n x).1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (χ_mem n x).2 (norm_nonneg (D x))
    · rw [norm_smul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC n x) (norm_nonneg (f x))

omit [FiniteDimensional ℝ E] in
private theorem cutoff_F_error {μ : Measure E} {f : E → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun n => energy μ (fun x => F f n x-f x)) atTop (𝓝 0) := by
  have hB := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  refine energy_tendsto_zero_of_domination hB
    (fun n => (cutoff_F_mem hf n).aestronglyMeasurable.sub hf.aestronglyMeasurable) ?_ ?_
  · intro n
    exact Eventually.of_forall fun x => by
      change ‖χ n x*f x-f x‖^2 ≤ ‖f x‖^2
      rw [← sub_one_mul,norm_mul]
      have hh : ‖χ n x - 1‖ * ‖f x‖ ≤ ‖f x‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (χ_diff_bound n x) (norm_nonneg (f x))
      exact pow_le_pow_left₀ (by positivity) hh 2
  · exact Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((χ_approx x).mono fun n hn => by
        symm
        exact show χ n x*f x-f x = 0 by rw [hn.1,one_mul,sub_self])

set_option maxHeartbeats 400000 in
private theorem cutoff_G_error {μ : Measure E} {f : E → ℝ} {D : E → H}
    (hf : MemLp f 2 μ) (hD : MemLp D 2 μ) :
    Tendsto (fun n => energy μ (fun x => G f D n x-D x)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hCb⟩ := χ_bound (E := E)
  have hB : Integrable (fun x => 2*‖D x‖^2 + (2*C^2)*‖f x‖^2) μ :=
    (((memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).1 hD).const_mul 2).add
    (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).const_mul (2*C^2))
  refine energy_tendsto_zero_of_domination hB
    (fun n => (cutoff_G_mem hf hD n).aestronglyMeasurable.sub hD.aestronglyMeasurable) ?_ ?_
  · intro n
    refine Eventually.of_forall fun x => ?_
    have hU : ‖G f D n x-D x‖ ≤ ‖D x‖+C*‖f x‖ := by
      rw [G_diff]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (χ_diff_bound n x)
          (norm_nonneg (D x))
      · rw [norm_smul,mul_comm C]
        exact mul_le_mul_of_nonneg_left (hCb n x) (norm_nonneg (f x))
    exact (pow_le_pow_left₀ (norm_nonneg _) hU 2).trans (by
      nlinarith [sq_nonneg (‖D x‖-C*‖f x‖)])
  · exact Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((χ_approx x).mono fun n hn => by
        symm
        exact show χ n x • D x + f x • fderiv ℝ (χ n) x-D x = 0 by
          rw [hn.1,hn.2,one_smul,smul_zero,add_zero,sub_self])

set_option maxHeartbeats 400000 in
/-- Both errors converge strongly for genuine distributional cutoffs.
Both cutoff data have compact support and the function preserves nonnegativity a.e. -/
theorem weak_cutoff_approximation {μ : Measure E} {f : E → ℝ} {D : E → H}
    (hD : HasWeakFDeriv f D) (hf : MemLp f 2 μ) (hD2 : MemLp D 2 μ) :
    ∃ fn : ℕ → E → ℝ, ∃ Dn : ℕ → E → H,
      (∀ n, HasWeakFDeriv (fn n) (Dn n) ∧
        HasCompactSupport (fn n) ∧ HasCompactSupport (Dn n) ∧
        MemLp (fn n) 2 μ ∧ MemLp (Dn n) 2 μ ∧
        ((∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ fn n x)) ∧
      Tendsto (fun n => energy μ (fun x => fn n x - f x)) atTop (𝓝 0) ∧
      Tendsto (fun n => energy μ (fun x => Dn n x - D x)) atTop (𝓝 0) := by
  refine ⟨F f,G f D,?_,cutoff_F_error hf,cutoff_G_error hf hD2⟩
  intro n
  have hc : ContDiff ℝ ∞ (χ n : E → ℝ) := χ_smooth n
  have hs : HasCompactSupport (χ n : E → ℝ) := χ_support n
  have hF : HasCompactSupport (F f n) := hs.mul_right
  have hG : HasCompactSupport (G f D n) := by
    have h₁ : HasCompactSupport (fun x => χ n x • D x) := hs.smul_right
    have hχD : HasCompactSupport (fderiv ℝ (χ n : E → ℝ)) := hs.fderiv ℝ
    have h₂ : HasCompactSupport (f • fderiv ℝ (χ n : E → ℝ)) :=
      HasCompactSupport.smul_left (f := f) hχD
    exact h₁.add h₂
  refine ⟨hD.smooth_mul hc hs,hF,hG,cutoff_F_mem hf n,cutoff_G_mem hf hD2 n,?_⟩
  intro hh
  exact hh.mono (fun x hx => mul_nonneg (χ_mem n x).1 hx)

end

end ColdStartV13.WeightedSobolevCutoff
