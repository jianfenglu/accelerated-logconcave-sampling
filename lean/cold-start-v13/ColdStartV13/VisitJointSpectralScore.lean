import ColdStartV13.VisitSpectralAdjointNegligible
import ColdStartV13.VisitConditionalAdjointTransport

/-! Fixed-position uniform spectral tail with a genuinely joint raw-score fourth
moment. No uniform fourth-moment bound on the conditional score is assumed. -/
namespace ColdStartV13.VisitJointSpectralScore
open MeasureTheory ProbabilityTheory Real Filter Set
open ColdStartV13.VisitSpectralWeightedTail ColdStartV13.VisitConditionalAdjointTransport
open scoped ENNReal
noncomputable section
variable {X O E : Type*} [MeasurableSpace X] [MeasurableSpace O]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
open private sqNorm_memLp from ColdStartV13.VisitSpectralWeightedTail

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem lp_of_fourth {m : Measure O} {f : O → E} (hf : AEStronglyMeasurable f m)
    (hI : Integrable (fun o => ‖f o‖^4) m) : MemLp f 4 m := by
  apply (integrable_norm_rpow_iff hf (by norm_num) (by norm_num)).1
  simpa using hI

private theorem lp_of_tail {m : Measure O} [IsProbabilityMeasure m] {r : O → ℝ}
    (hr : Measurable r) (h0 : ∀ o, 0 ≤ r o) {b δ : ℝ}
    (hT : (∫⁻ x in {x | b < r x}, ENNReal.ofReal (r x^4) ∂m) ≤ ENNReal.ofReal δ) :
    MemLp r 4 m := by
  let s : Set O := {x | b < r x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hr
  have hSlow : (∫⁻ x in sᶜ, ENNReal.ofReal (r x^4) ∂m) < ∞ := by
    have hB : (∫⁻ x in sᶜ, ENNReal.ofReal (r x^4) ∂m) ≤ ENNReal.ofReal (b^4)*m (sᶜ) := by
      rw [←setLIntegral_const (μ:=m)]
      apply setLIntegral_mono' hs.compl
      intro x hx
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (h0 x) (le_of_not_gt hx) 4)
    exact hB.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  have h4 : (∫⁻ x, ENNReal.ofReal (r x^4) ∂m) < ∞ := by
    rw [←lintegral_add_compl _ hs]
    exact ENNReal.add_lt_top.mpr ⟨hT.trans_lt ENNReal.ofReal_lt_top,hSlow⟩
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num) (by norm_num) hr.aestronglyMeasurable).mpr
  convert h4 using 1
  apply lintegral_congr
  intro x
  rw [show (4:ℝ≥0∞).toReal = (4:ℕ) by norm_num,ENNReal.rpow_natCast,←ofReal_norm,
    Real.norm_of_nonneg (h0 x),ENNReal.ofReal_pow (h0 x)]

private theorem sqrt_linear_majorant {M Z : ℝ} (hM : 0 < M) (hZ : 0 ≤ Z) :
    2*√Z ≤ (M+Z)/√M := by
  rw [le_div_iff₀ (sqrt_pos.mpr hM)]
  nlinarith only [sq_nonneg (√M-√Z),sq_sqrt hM.le,sq_sqrt hZ]

set_option maxHeartbeats 400000 in
theorem joint_weighted_spectral_score (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X O) [IsMarkovKernel κ] (r : X×O → ℝ) (hr : Measurable r)
    (hr0 : ∀ z, 0 ≤ r z) (u : X×O → E) (hu : Measurable u) (j : X → E)
    (h2 : Integrable (fun z => ‖u z‖^2) (ν ⊗ₘ κ))
    (h4 : Integrable (fun z => ‖u z-j z.1‖^4) (ν ⊗ₘ κ))
    {b δ M : ℝ} (hd : 0 ≤ δ) (hM : 0 < M)
    (hMoment : (∫ z, ‖u z-j z.1‖^4 ∂(ν ⊗ₘ κ)) ≤ M)
    (hTail : ∀ᵐ x ∂ν, (∫⁻ o in {o | b < r (x,o)}, ENNReal.ofReal (r (x,o)^4) ∂κ x) ≤ ENNReal.ofReal δ) :
    Integrable (fun z => r z^2*‖u z‖^2) (ν ⊗ₘ κ) ∧
      (∫ z, r z^2*‖u z‖^2 ∂(ν ⊗ₘ κ)) ≤
        (b^2+2*√δ)*(∫ z, ‖u z‖^2 ∂(ν ⊗ₘ κ)) + 8*√δ*√M := by
  let k := b^2+2*√δ
  let α := 4*√δ/√M
  have hα : 0 ≤ α := by unfold α; positivity
  let D := fun z : X×O => r z^2*‖u z‖^2
  let B := fun z : X×O => k*‖u z‖^2+α*(M+‖u z-j z.1‖^4)
  have hB : Integrable B (ν ⊗ₘ κ) :=
    (h2.const_mul k).add (((integrable_const M).add h4).const_mul α)
  have hDI := conditional_nonnegative_energy ν κ D B ((hr.pow_const 2).mul (hu.norm.pow_const 2))
    (fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hB (by
      filter_upwards [hTail,(Measure.integrable_compProd_iff h4.aestronglyMeasurable).mp h4 |>.1,
        (Measure.integrable_compProd_iff h2.aestronglyMeasurable).mp h2 |>.1] with x ht h4x h2x
      let m := κ x
      let v := fun o => u (x,o)
      let s := fun o => r (x,o)
      have hv : Measurable v := hu.comp (measurable_const.prodMk measurable_id)
      have hs : Measurable s := hr.comp (measurable_const.prodMk measurable_id)
      have hVm := lp_of_fourth ((hv.sub measurable_const).aestronglyMeasurable) h4x
      have hV : MemLp v 4 m := by
        simpa only [Pi.add_apply,Pi.sub_apply,sub_add_cancel] using hVm.add (memLp_const (μ:=m) (j x))
      have hR := lp_of_tail hs (fun _ => hr0 _) ht
      have hRI : MemLp (fun o => s o^2) 2 m := by
        have he (o : O) : ‖s o‖=s o := Real.norm_of_nonneg (hr0 _)
        simpa only [he] using sqNorm_memLp hR
      refine ⟨hRI.integrable_mul (sqNorm_memLp hV),?_⟩
      let Z := ∫ o, ‖v o-j x‖^4 ∂m
      have hZ : 0 ≤ Z := integral_nonneg fun _ => by positivity
      have hW := weighted_tail_centered_of_lintegral hs (fun _ => hr0 _) hV (j x) hd ht
      change (∫ o, s o^2*‖v o‖^2 ∂m) ≤ ∫ o, k*‖v o‖^2+α*(M+‖v o-j x‖^4) ∂m
      have h4x' : Integrable (fun o => α*(M+‖v o-j x‖^4)) m := ((integrable_const M).add h4x).const_mul α
      have h2x' : Integrable (fun o => k*‖v o‖^2) m := h2x.const_mul k
      rw [integral_add h2x' h4x',
        integral_const_mul,integral_const_mul,integral_add (integrable_const M) h4x]
      simp only [integral_const,probReal_univ,one_smul]
      refine hW.trans (add_le_add_right ?_ _)
      have hlin := mul_le_mul_of_nonneg_left (sqrt_linear_majorant hM hZ) (show 0≤4*√δ by positivity)
      change 8*√δ*√Z ≤ α*(M+Z)
      unfold α
      convert hlin using 1 <;> ring)
  refine ⟨hDI.1,hDI.2.trans ?_⟩
  unfold B
  have hi : Integrable (fun z => α*(M+‖u z-j z.1‖^4)) (ν ⊗ₘ κ) := ((integrable_const M).add h4).const_mul α
  rw [integral_add (h2.const_mul k) hi,integral_const_mul,
    integral_const_mul,integral_add (integrable_const M) h4]
  simp only [integral_const,probReal_univ,one_smul]
  refine add_le_add_right ((mul_le_mul_of_nonneg_left (add_le_add_right hMoment M) hα).trans_eq ?_) _
  unfold α
  field_simp [(sqrt_pos.mpr hM).ne']
  linear_combination -8*√δ*(sq_sqrt hM.le)

end
end ColdStartV13.VisitJointSpectralScore
