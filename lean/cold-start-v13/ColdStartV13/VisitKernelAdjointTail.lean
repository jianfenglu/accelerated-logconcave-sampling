import ColdStartV13.VisitSpectralWeightedTail
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The Appendix B spectral remainder uses a uniform conditional tail,
but only a global score fourth moment. The reference j may vary with
retained state and stays constant on each true conditional fibre. -/
namespace ColdStartV13.VisitKernelAdjointTail
open Real MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.VisitSpectralWeightedTail
open private cauchy_nonneg sqNorm_memLp from ColdStartV13.VisitSpectralWeightedTail
open scoped ENNReal
noncomputable section
variable {A Z E : Type*} [MeasurableSpace A] [MeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 330000 in
theorem kernel_spectral_tail_to_global_moment (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A Z) [IsMarkovKernel κ] (r : A×Z → ℝ)
    (hrM : Measurable r) (hr₀ : ∀ q, 0 ≤ r q) (u : A×Z → E)
    (hu : MemLp u 4 (ν ⊗ₘ κ)) (j : A → E)
    (hw : MemLp (fun q => u q-j q.1) 4 (ν ⊗ₘ κ))
    {b δ : ℝ} (hδ : 0 ≤ δ)
    (hTail : ∀ᵐ a ∂ν, (∫⁻ z in {z | b < r (a,z)}, ENNReal.ofReal ((r (a,z))^4) ∂κ a) ≤ ENNReal.ofReal δ) :
    (∫ q, (r q)^2*‖u q‖^2 ∂ν ⊗ₘ κ) ≤
      (b^2+2*√δ)*(∫ q, ‖u q‖^2 ∂ν ⊗ₘ κ) +
      8*√δ*√(∫ q, ‖u q-j q.1‖^4 ∂ν ⊗ₘ κ) := by
  let μ := ν ⊗ₘ κ
  have hrₐ (a : A) : Measurable (fun z => r (a,z)) :=
    hrM.comp (measurable_const.prodMk measurable_id)
  let g := fun q : A×Z => ENNReal.ofReal ((r q)^4)
  have hMg : Measurable g := (hrM.pow_const 4).ennreal_ofReal
  have hG : (∫⁻ q, g q ∂μ) < ∞ := by
    rw [Measure.lintegral_compProd hMg]
    refine (lintegral_mono_ae (g:=fun _ : A => ENNReal.ofReal δ+ENNReal.ofReal (b^4))
      (hTail.mono fun a ha => ?_)).trans_lt ?_
    · let s := {z | b < r (a,z)}
      have hs : MeasurableSet s := measurableSet_lt measurable_const (hrₐ a)
      change (∫⁻ z, ENNReal.ofReal ((r (a,z))^4) ∂κ a) ≤ _
      rw [←lintegral_add_compl _ hs]
      refine add_le_add ha ?_
      calc
        _ ≤ ∫⁻ _ in sᶜ, ENNReal.ofReal (b^4) ∂κ a := by
          apply setLIntegral_mono' hs.compl
          intro z hz
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hr₀ (a,z)) (le_of_not_gt hz) 4)
        _ ≤ ENNReal.ofReal (b^4) := by
          rw [setLIntegral_const]
          have hm : κ a sᶜ ≤ 1 := by
            calc
              κ a sᶜ ≤ κ a Set.univ := measure_mono (subset_univ _)
              _ = 1 := measure_univ
          exact mul_le_of_le_one_right (by positivity) hm
    · have he : (∫⁻ _ : A, ENNReal.ofReal δ+ENNReal.ofReal (b^4) ∂ν) =
          ENNReal.ofReal δ+ENNReal.ofReal (b^4) := by simp
      rw [he]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩
  have hr : MemLp r 4 μ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (by norm_num) (by norm_num) hrM.aestronglyMeasurable).mpr
    convert hG using 1
    apply lintegral_congr
    intro q
    change ‖r q‖ₑ ^ (4:ℝ≥0∞).toReal = ENNReal.ofReal ((r q)^4)
    rw [show (4:ℝ≥0∞).toReal = (4:ℕ) by norm_num,ENNReal.rpow_natCast,←ofReal_norm,
      Real.norm_of_nonneg (hr₀ q),ENNReal.ofReal_pow (hr₀ q)]
  have hr₂ : MemLp (fun q => (r q)^2) 2 μ := by
    have he (q : A×Z) : ‖r q‖ = r q := Real.norm_of_nonneg (hr₀ q)
    simpa only [he] using sqNorm_memLp hr
  have hu₂ : MemLp (fun q => ‖u q‖^2) 2 μ := sqNorm_memLp hu
  have hP : Integrable (fun q => (r q)^2*‖u q‖^2) μ := hr₂.integrable_mul hu₂
  have hU : Integrable (fun q => ‖u q‖^2) μ := hu₂.integrable (by norm_num)
  have hW : Integrable (fun q => ‖u q-j q.1‖^4) μ := hw.integrable_norm_pow (p:=4) (by norm_num)
  have hU₄ : Integrable (fun q => ‖u q‖^4) μ := hu.integrable_norm_pow (p:=4) (by norm_num)
  let P := fun a => ∫ z, r (a,z)^2*‖u (a,z)‖^2 ∂κ a
  let U := fun a => ∫ z, ‖u (a,z)‖^2 ∂κ a
  let W := fun a => ∫ z, ‖u (a,z)-j a‖^4 ∂κ a
  have hPI : Integrable P ν := by
    have h := (Measure.integrable_compProd_iff hP.aestronglyMeasurable).mp hP |>.2
    simpa only [P,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] using h
  have hUI : Integrable U ν := by
    have h := (Measure.integrable_compProd_iff hU.aestronglyMeasurable).mp hU |>.2
    simpa only [U,Real.norm_of_nonneg (sq_nonneg _)] using h
  have hWI : Integrable W ν := by
    have h := (Measure.integrable_compProd_iff hW.aestronglyMeasurable).mp hW |>.2
    simpa only [W,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)] using h
  have hW₀ (a : A) : 0 ≤ W a := integral_nonneg fun _ => by positivity
  have hSq (a : A) : (√(W a))^2 = W a := sq_sqrt (hW₀ a)
  have hWsqrt : MemLp (fun a => √(W a)) 2 ν := by
    apply (memLp_two_iff_integrable_sq (continuous_sqrt.comp_aestronglyMeasurable
      hWI.aestronglyMeasurable)).mpr
    simpa only [hSq] using hWI
  have hJens : (∫ a, √(W a) ∂ν) ≤ √(∫ a, W a ∂ν) := by
    have hh := cauchy_nonneg hWsqrt (memLp_const (μ:=ν) (p:=2) (1:ℝ))
      (fun _ => sqrt_nonneg _) (fun _ => zero_le_one)
    simpa only [hSq,mul_one,one_pow,integral_const,probReal_univ,one_smul,sqrt_one] using hh
  have hUa : ∀ᵐ a ∂ν, MemLp (fun z => u (a,z)) 4 (κ a) := by
    have hI := (Measure.integrable_compProd_iff hU₄.aestronglyMeasurable).mp hU₄ |>.1
    have hM := (Measure.integrable_compProd_iff (hu.integrable (by norm_num)).aestronglyMeasurable).mp
      (hu.integrable (by norm_num)) |>.1
    filter_upwards [hI,hM] with a ha hm
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (by norm_num) (by norm_num) hm.aestronglyMeasurable).mpr
    have h4 := (hasFiniteIntegral_iff_norm (fun z => ‖u (a,z)‖^4)).mp ha.2
    convert h4 using 1
    apply lintegral_congr
    intro z
    rw [show (4:ℝ≥0∞).toReal = (4:ℕ) by norm_num,ENNReal.rpow_natCast,←ofReal_norm,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4),ENNReal.ofReal_pow (norm_nonneg _)]
  have hPt : ∀ᵐ a ∂ν, P a ≤ (b^2+2*√δ)*U a+8*√δ*√(W a) := by
    filter_upwards [hTail,hUa] with a hTa hUa
    exact weighted_tail_centered_of_lintegral (hrₐ a) (fun z => hr₀ (a,z)) hUa (j a) hδ hTa
  rw [Measure.integral_compProd hP,Measure.integral_compProd hU,Measure.integral_compProd hW]
  calc
    _ ≤ ∫ a, (b^2+2*√δ)*U a+8*√δ*√(W a) ∂ν :=
      integral_mono_ae hPI ((hUI.const_mul _).add ((hWsqrt.integrable (by norm_num)).const_mul _)) hPt
    _ = (b^2+2*√δ)*(∫ a, U a ∂ν)+8*√δ*(∫ a, √(W a) ∂ν) := by
      rw [integral_add (hUI.const_mul _) ((hWsqrt.integrable (by norm_num)).const_mul _),
        integral_const_mul,integral_const_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hJens (show 0 ≤ 8*√δ by positivity))

theorem kernel_adjoint_negligible (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A Z) [IsMarkovKernel κ] (r : A×Z → ℝ)
    (hrM : Measurable r) (hr₀ : ∀ q, 0 ≤ r q) (u : A×Z → E)
    (hu : MemLp u 4 (ν ⊗ₘ κ)) (j : A → E)
    (hw : MemLp (fun q => u q-j q.1) 4 (ν ⊗ₘ κ))
    {b C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hMoment : (∫ q, ‖u q-j q.1‖^4 ∂ν ⊗ₘ κ) ≤ (2:ℝ)^(L*C))
    (hTail : ∀ᵐ a ∂ν, (∫⁻ z in {z | b < r (a,z)}, ENNReal.ofReal ((r (a,z))^4) ∂κ a) ≤
      ENNReal.ofReal ((2:ℝ)^(-L*(C+8)))) :
    (∫ q, (r q)^2*‖u q‖^2 ∂ν ⊗ₘ κ) ≤
      (b^2+2)*(∫ q, ‖u q‖^2 ∂ν ⊗ₘ κ) + 8*(2:ℝ)^(-4*L) := by
  let δ := (2:ℝ)^(-L*(C+8))
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hd1 : √δ ≤ 1 := by
    refine (sqrt_le_sqrt ?_).trans_eq sqrt_one
    dsimp [δ]
    refine rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (by linarith)
  have hS : √δ*√((2:ℝ)^(L*C)) = (2:ℝ)^(-4*L) := by
    dsimp [δ]
    rw [←sqrt_mul (by positivity : 0 ≤ (2:ℝ)^(-L*(C+8))),←rpow_add (by norm_num : 0 < (2:ℝ)),
      sqrt_eq_rpow,←rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    congr 1
    ring
  have h := kernel_spectral_tail_to_global_moment ν κ r hrM hr₀ u hu j hw hd hTail
  refine h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => by positivity)
  · calc
      _ ≤ 8*√δ*√((2:ℝ)^(L*C)) :=
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt hMoment) (by positivity)
      _ = _ := by rw [mul_assoc,hS]

end
end ColdStartV13.VisitKernelAdjointTail
open ColdStartV13.VisitKernelAdjointTail
#print axioms kernel_spectral_tail_to_global_moment

#print axioms kernel_adjoint_negligible
