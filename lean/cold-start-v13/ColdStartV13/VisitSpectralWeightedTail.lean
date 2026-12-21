import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional spectral-tail removal for the Appendix B position-adjoint
term. The reference vector is constant on this retained fibre; its
squared norm is bounded by the fibre second moment via Jensen. -/
namespace ColdStartV13.VisitSpectralWeightedTail
open Real MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

private theorem sqNorm_memLp {μ : Measure Ω} {u : Ω → E} (hu : MemLp u 4 μ) :
    MemLp (fun x => ‖u x‖^2) 2 μ := by
  apply (memLp_two_iff_integrable_sq (hu.aestronglyMeasurable.norm.pow 2)).mpr
  simpa only [Pi.pow_apply,←pow_mul] using hu.integrable_norm_pow (p:=4) (by norm_num)

private theorem cauchy_nonneg {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    (∫ x, f x*g x ∂μ) ≤ √(∫ x, f x^2 ∂μ)*√(∫ x, g x^2 ∂μ) := by
  have h₂ : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg h₂ (ae_of_all _ hf₀) (ae_of_all _ hg₀)
      (by simpa using hf) (by simpa using hg)
  simpa only [sqrt_eq_rpow,show (2:ℝ) = (2:ℕ) by norm_num,rpow_natCast] using h

set_option maxHeartbeats 370000 in
theorem weighted_tail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : Ω → ℝ} (hr : MemLp r 4 μ) (hrM : Measurable r)
    (hr₀ : ∀ x, 0 ≤ r x)
    {u : Ω → E} (hu : MemLp u 4 μ) {bar : E}
    (hMean : ‖bar‖^2 ≤ ∫ x, ‖u x‖^2 ∂μ)
    {b δ : ℝ}
    (hTail : (∫ x in {x | b < r x}, r x^4 ∂μ) ≤ δ) :
    (∫ x, r x^2*‖u x‖^2 ∂μ) ≤
      (b^2+2*√δ)*(∫ x, ‖u x‖^2 ∂μ)+
        2*√δ*√(∫ x, ‖u x-bar‖^4 ∂μ) := by
  let s : Set Ω := {x | b < r x}
  let ρ := μ.restrict s
  have hs : MeasurableSet s := measurableSet_lt measurable_const hrM
  have hf : MemLp (fun x => r x^2) 2 μ := by
    simpa only [Real.norm_of_nonneg (hr₀ _)] using sqNorm_memLp hr
  have h2 : MemLp (fun x => ‖u x‖^2) 2 μ := sqNorm_memLp hu
  have hC : MemLp (fun x => u x-bar) 4 μ := hu.sub (memLp_const _)
  have h4 : MemLp (fun x => ‖u x-bar‖^2) 2 μ := sqNorm_memLp hC
  have hI : Integrable (fun x => r x^2*‖u x‖^2) μ := hf.integrable_mul h2
  have hIR (g : Ω → ℝ) (hg : MemLp g 2 μ) : Integrable (fun x => r x^2*g x) ρ :=
    (hf.restrict s).integrable_mul (hg.restrict s)
  have hU : Integrable (fun x => ‖u x‖^2) μ := h2.integrable (by norm_num)
  have hG : Integrable (fun x => ‖u x-bar‖^4) μ := hC.integrable_norm_pow (p:=4) (by norm_num)
  have hMain : (∫ x in sᶜ, r x^2*‖u x‖^2 ∂μ) ≤ b^2*(∫ x, ‖u x‖^2 ∂μ) := calc
    _ ≤ ∫ x in sᶜ, b^2*‖u x‖^2 ∂μ := by
      apply setIntegral_mono_on hI.integrableOn (hU.const_mul _).integrableOn hs.compl
      intro x hx
      have ht : r x ≤ b := le_of_not_gt hx
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr₀ x) ht 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun x => sq_nonneg (‖u x‖)) hU
  have hMass : √(∫ _x : Ω, (1:ℝ)^2 ∂ρ) ≤ 1 := by
    calc
      _ = √(μ.real s) := by norm_num [integral_const,ρ,measureReal_restrict_apply_univ]
      _ ≤ _ := by simpa only [sqrt_one] using sqrt_le_sqrt (measureReal_le_one (μ:=μ) (s:=s))
  have hR : (∫ x, r x^2 ∂ρ) ≤ √δ := by
    have hh := cauchy_nonneg (hf.restrict s) (memLp_const (μ:=ρ) (p:=2) (1:ℝ))
      (fun x => sq_nonneg (r x)) (fun _ => zero_le_one)
    simp only [mul_one,←pow_mul] at hh
    refine hh.trans ?_
    exact (mul_le_mul (sqrt_le_sqrt hTail) hMass (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq (mul_one _)
  have hCross : (∫ x, r x^2*‖u x-bar‖^2 ∂ρ) ≤
      √δ*√(∫ x, ‖u x-bar‖^4 ∂μ) := by
    have hh := cauchy_nonneg (hf.restrict s) (h4.restrict s)
      (fun x => sq_nonneg (r x)) (fun x => sq_nonneg (‖u x-bar‖))
    simp only [←pow_mul] at hh
    refine hh.trans (mul_le_mul (sqrt_le_sqrt hTail) (sqrt_le_sqrt ?_) (sqrt_nonneg _) (sqrt_nonneg _))
    exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => by positivity) hG
  have hP (x : Ω) : ‖u x‖^2 ≤ 2*‖bar‖^2+2*‖u x-bar‖^2 := by
    have h := norm_add_le (u x-bar) bar
    rw [sub_add_cancel] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (‖u x-bar‖-‖bar‖)])
  have hS : (∫ x in s, r x^2*‖u x‖^2 ∂μ) ≤
      2*√δ*(∫ x, ‖u x‖^2 ∂μ)+2*√δ*√(∫ x, ‖u x-bar‖^4 ∂μ) := calc
    _ ≤ ∫ x, (2*‖bar‖^2)*(r x^2)+2*(r x^2*‖u x-bar‖^2) ∂ρ := by
      have h1 : Integrable (fun x => r x^2) ρ := (hf.restrict s).integrable (by norm_num)
      refine integral_mono hI.integrableOn ((h1.const_mul _).add ((hIR _ h4).const_mul _)) fun x => ?_
      calc
        _ ≤ r x^2*(2*‖bar‖^2+2*‖u x-bar‖^2) := mul_le_mul_of_nonneg_left (hP x) (sq_nonneg _)
        _ = _ := by ring
    _ = (2*‖bar‖^2)*(∫ x, r x^2 ∂ρ)+2*(∫ x, r x^2*‖u x-bar‖^2 ∂ρ) := by
      have h1 : Integrable (fun x => r x^2) ρ := (hf.restrict s).integrable (by norm_num)
      rw [integral_add (h1.const_mul _) ((hIR _ h4).const_mul _),integral_const_mul,integral_const_mul]
    _ ≤ (2*‖bar‖^2)*√δ+2*(√δ*√(∫ x, ‖u x-bar‖^4 ∂μ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hR (by positivity))
        (mul_le_mul_of_nonneg_left hCross (by norm_num))
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hMean (sqrt_nonneg δ)
      nlinarith
  rw [←integral_add_compl hs hI]
  linarith

variable [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem mean_norm_pow {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : Ω → E} {q : ℕ} (hq : 1 ≤ q) (hu : MemLp u q μ) :
    ‖∫ x, u x ∂μ‖^q ≤ ∫ x, ‖u x‖^q ∂μ := by
  have h1 : (1:ℝ≥0∞) ≤ (q:ℝ≥0∞) := by exact_mod_cast hq
  have hI : Integrable u μ := hu.integrable h1
  have h0 : q ≠ 0 := by omega
  have hJ := (convexOn_pow (𝕜:=ℝ) q).map_integral_le
    (f:=fun x => ‖u x‖) (μ:=μ) (continuous_id.pow q).continuousOn isClosed_Ici
    (ae_of_all _ fun x => norm_nonneg (u x)) hI.norm (hu.integrable_norm_pow h0)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm u) q).trans ?_
  exact hJ

private theorem fourth_add_bound {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    (a+b)^4 ≤ 8*(a^4+b^4) := by
  have h2 : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have h4 := pow_le_pow_left₀ (sq_nonneg (a+b)) h2 (2:ℕ)
  nlinarith [sq_nonneg (a^2-b^2)]

theorem centered_fourth {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : Ω → E} (hu : MemLp u 4 μ) (j : E) :
    let bar := ∫ x, u x ∂μ
    (∫ x, ‖u x-bar‖^4 ∂μ) ≤ 16*(∫ x, ‖u x-j‖^4 ∂μ) := by
  let bar := ∫ x, u x ∂μ
  let w := fun x => u x-j
  have hw : MemLp w 4 μ := hu.sub (memLp_const _)
  have huI : Integrable u μ := hu.integrable (by norm_num)
  have hw₄ : Integrable (fun x => ‖w x‖^4) μ := hw.integrable_norm_pow (p:=4) (by norm_num)
  have hC : MemLp (fun x => u x-bar) 4 μ := hu.sub (memLp_const _)
  have hCI := hC.integrable_norm_pow (p:=4) (by norm_num)
  have he : (∫ x, w x ∂μ) = bar-j := by
    unfold w bar
    rw [integral_sub huI (integrable_const j)]
    simp
  have hB := mean_norm_pow (q:=4) (by norm_num) hw
  rw [he] at hB
  have hPoint (x : Ω) : ‖u x-bar‖^4 ≤ 8*(‖w x‖^4+‖bar-j‖^4) := by
    have hE : u x-bar = w x-(bar-j) := by unfold w; abel
    rw [hE]
    have hT := norm_sub_le (w x) (bar-j)
    exact (pow_le_pow_left₀ (norm_nonneg _) hT 4).trans
      (fourth_add_bound (norm_nonneg _) (norm_nonneg _))
  calc
    _ ≤ ∫ x, 8*(‖w x‖^4+‖bar-j‖^4) ∂μ :=
      integral_mono hCI ((hw₄.add (integrable_const _)).const_mul _) hPoint
    _ = 8*((∫ x, ‖w x‖^4 ∂μ)+‖bar-j‖^4) := by
      rw [integral_const_mul,integral_add hw₄ (integrable_const _)]
      simp
    _ ≤ _ := by
      change 8*((∫ x, ‖w x‖^4 ∂μ)+‖bar-j‖^4) ≤ 16*(∫ x, ‖w x‖^4 ∂μ)
      linarith

theorem weighted_tail_centered {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : Ω → ℝ} (hr : MemLp r 4 μ) (hrM : Measurable r) (hr₀ : ∀ x, 0 ≤ r x)
    {u : Ω → E} (hu : MemLp u 4 μ) (j : E) {b δ : ℝ}
    (hTail : (∫ x in {x | b < r x}, r x^4 ∂μ) ≤ δ) :
    (∫ x, r x^2*‖u x‖^2 ∂μ) ≤
      (b^2+2*√δ)*(∫ x, ‖u x‖^2 ∂μ) + 8*√δ*√(∫ x, ‖u x-j‖^4 ∂μ) := by
  have hMean := mean_norm_pow (q:=2) (by norm_num) (hu.mono_exponent (by norm_num))
  have hh := weighted_tail hr hrM hr₀ hu hMean hTail
  refine hh.trans (add_le_add_right ?_ _)
  calc
    _ ≤ 2*√δ*√(16*(∫ x, ‖u x-j‖^4 ∂μ)) :=
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt (centered_fourth hu j)) (by positivity)
    _ = _ := by
      rw [sqrt_mul (by norm_num : 0 ≤ (16:ℝ)),show √(16:ℝ) = 4 from (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
      ring

theorem weighted_tail_centered_of_lintegral {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : Ω → ℝ} (hrM : Measurable r) (hr₀ : ∀ x, 0 ≤ r x)
    {u : Ω → E} (hu : MemLp u 4 μ) (j : E) {b δ : ℝ}
    (hδ : 0 ≤ δ) (hTail : (∫⁻ x in {x | b < r x}, ENNReal.ofReal (r x^4) ∂μ) ≤ ENNReal.ofReal δ) :
    (∫ x, r x^2*‖u x‖^2 ∂μ) ≤
      (b^2+2*√δ)*(∫ x, ‖u x‖^2 ∂μ) + 8*√δ*√(∫ x, ‖u x-j‖^4 ∂μ) := by
  let s : Set Ω := {x | b < r x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hrM
  have hSlow : (∫⁻ x in sᶜ, ENNReal.ofReal (r x^4) ∂μ) < ∞ := by
    have hB : (∫⁻ x in sᶜ, ENNReal.ofReal (r x^4) ∂μ) ≤ ENNReal.ofReal (b^4)*μ (sᶜ) := by
      rw [←setLIntegral_const (μ:=μ)]
      apply setLIntegral_mono' hs.compl
      intro x hx
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hr₀ x) (le_of_not_gt hx) 4)
    exact hB.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  have h4 : (∫⁻ x, ENNReal.ofReal (r x^4) ∂μ) < ∞ := by
    rw [←lintegral_add_compl _ hs]
    exact ENNReal.add_lt_top.mpr ⟨hTail.trans_lt ENNReal.ofReal_lt_top,hSlow⟩
  have hr : MemLp r 4 μ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (by norm_num) (by norm_num) hrM.aestronglyMeasurable).mpr
    convert h4 using 1
    apply lintegral_congr
    intro x
    rw [show (4:ℝ≥0∞).toReal = (4:ℕ) by norm_num,ENNReal.rpow_natCast,←ofReal_norm,
      Real.norm_of_nonneg (hr₀ x),ENNReal.ofReal_pow (hr₀ x)]
  have hRI (x : Ω) : ‖r x‖^4 = r x^4 := by rw [Real.norm_of_nonneg (hr₀ x)]
  have hR : Integrable (fun x => r x^4) μ := by simpa only [hRI] using hr.integrable_norm_pow (p:=4) (by norm_num)
  refine weighted_tail_centered hr hrM hr₀ hu j ((ENNReal.ofReal_le_ofReal_iff hδ).mp ?_)
  rw [ofReal_integral_eq_lintegral_ofReal hR.integrableOn (ae_of_all _ fun _ => by positivity)]
  exact hTail

end
end ColdStartV13.VisitSpectralWeightedTail

open ColdStartV13.VisitSpectralWeightedTail
#print axioms weighted_tail
#print axioms centered_fourth
#print axioms weighted_tail_centered
#print axioms weighted_tail_centered_of_lintegral
