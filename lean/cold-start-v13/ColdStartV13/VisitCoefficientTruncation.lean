import ColdStartV13.VisitCoefficientTransportEnergy
import ColdStartV13.VisitCoefficientInterval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
/-! Spatial cutoff plus bounded smooth sine clipping. No third or fourth
moment of the conditional starting law is needed to recover the residual
energy: the spatial tail is charged only in L² velocity. -/
namespace ColdStartV13.VisitCoefficientTruncation
open MeasureTheory Filter Set Real
open AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff
open ColdStartV13.GaussianSobolev (V)
open private fatou_of_integral_bounds cutoff_pointwise_eventually from ColdStartV13.GibbsDensityLogSobolev
open scoped Topology
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Y" => V I
def rad (n : ℕ) := (n:ℝ)+1
theorem rad_pos (n : ℕ) : 0<rad n := by unfold rad;positivity
def clip (m : ℕ) (x : ℝ) := rad m*Real.sin (x/rad m)
theorem clip_deriv (m : ℕ) (x : ℝ) : HasDerivAt (clip m) (Real.cos (x/rad m)) x := by
  have h := (((hasDerivAt_id' x).div_const (rad m)).sin).const_mul (rad m)
  apply h.congr_deriv
  field_simp [(rad_pos m).ne']
theorem clip_bounds (m : ℕ) (x : ℝ) : |clip m x| ≤ rad m ∧ |clip m x| ≤ |x| := by
  unfold clip;rw [abs_mul,abs_of_pos (rad_pos m)]
  refine ⟨mul_le_of_le_one_right (rad_pos m).le (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩),?_⟩
  have hh := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x:=x/rad m)) (rad_pos m).le
  rw [abs_div,abs_of_pos (rad_pos m)] at hh
  exact hh.trans_eq (by field_simp [(rad_pos m).ne'])

theorem clip_limit (x : ℝ) : Tendsto (fun n => clip n x) atTop (𝓝 x) := by
  have hr : Tendsto rad atTop atTop := tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n => x/rad n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
  have h : (fun n => clip n x) = fun n => x*Real.sinc (x/rad n) := by
    funext n
    by_cases hx : x=0
    · subst x;simp [clip]
    · rw [Real.sinc_of_ne_zero (div_ne_zero hx (rad_pos n).ne'),clip]
      field_simp [(rad_pos n).ne']
  rw [h]
  simpa only [Real.sinc_zero,mul_one,Function.comp_apply] using
    (tendsto_const_nhds (x:=x)).mul ((Real.continuous_sinc.continuousAt.tendsto).comp ht)

def cut (m n : ℕ) (f : Y→ℝ) (x : Y) := radialSmoothCutoff (rad n) x*clip m (f x)

theorem actual_cut_deriv (m n : ℕ) (E : ℝ→Y→ℝ) (t : ℝ) (x w : Y) (D : ℝ)
    (hD : HasDerivAt (fun s => E s x) D t) (hE : DifferentiableAt ℝ (E t) x) :
    deriv (fun s => cut m n (E s) x) t+fderiv ℝ (cut m n (E t)) x w =
    radialSmoothCutoff (rad n) x*Real.cos (E t x/rad m)*(D+fderiv ℝ (E t) x w)+
      fderiv ℝ (radialSmoothCutoff (rad n)) x w * clip m (E t x) := by
  let χ := radialSmoothCutoff (rad n) (E:=Y)
  have hχ := (radialSmoothCutoff_contDiff (E:=Y) (rad_pos n)).differentiable (by simp) x
  have ht := ((clip_deriv m (E t x)).comp t hD).const_mul (χ x)
  have hx := hχ.hasFDerivAt.mul ((clip_deriv m (E t x)).hasFDerivAt.comp x hE.hasFDerivAt)
  rw [show deriv (fun s => cut m n (E s) x) t = _ from ht.deriv,
    show fderiv ℝ (cut m n (E t)) x = _ from hx.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,Function.comp_apply,smul_eq_mul,χ]
  ring

theorem cut_energy (m n : ℕ) (E : ℝ→Y→ℝ) (t : ℝ) (x w : Y) (D : ℝ)
    (hD : HasDerivAt (fun s => E s x) D t) (hE : DifferentiableAt ℝ (E t) x)
    (K : ℝ) (hK : ‖fderiv ℝ (radialSmoothCutoff (rad n)) x‖≤K/rad n) :
    (deriv (fun s => cut m n (E s) x) t+fderiv ℝ (cut m n (E t)) x w)^2 ≤
    2*(D+fderiv ℝ (E t) x w)^2+2*((K/rad n)*rad m)^2*‖w‖^2 := by
  rw [actual_cut_deriv m n E t x w D hD hE]
  let χ := radialSmoothCutoff (rad n) (E:=Y)
  let g := Real.cos (E t x/rad m)
  let V := D+fderiv ℝ (E t) x w
  have hχ := radialSmoothCutoff_mem_Icc (rad n) x
  have ha : |χ x*g*V| ≤ |V| := by
    rw [abs_mul,abs_mul,abs_of_nonneg hχ.1]
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact (mul_le_of_le_one_right hχ.1 (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)).trans hχ.2
  have hd : |fderiv ℝ χ x w| ≤ K/rad n*‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have hb : |fderiv ℝ χ x w*clip m (E t x)| ≤ (K/rad n)*rad m*‖w‖ := by
    rw [abs_mul]
    exact (mul_le_mul hd (clip_bounds ..).1 (abs_nonneg _) (le_trans (abs_nonneg _) hd)).trans_eq (by ring)
  have ha2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hb2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  simp only [sq_abs,mul_pow] at ha2 hb2
  change (χ x*g*V+fderiv ℝ χ x w*clip m (E t x))^2 ≤ 2*V^2+_
  nlinarith [sq_nonneg (χ x*g*V-fderiv ℝ χ x w*clip m (E t x))]
theorem recover_energy (law : Measure Y) [IsFiniteMeasure law] (E : Y→ℝ) (hm : Measurable E)
    (C Vw : ℝ) (h :
      ∀ m n,(∫ y,(cut m n E y)^2 ∂law) ≤ C+(rad m)^2*Vw/(rad n)^2) :
    Integrable (fun y => (E y)^2) law ∧ (∫ y,(E y)^2 ∂law)≤C := by
  have hclip (m : ℕ) : Measurable (fun y => clip m (E y)) :=
    (Differentiable.continuous (f := clip m) (fun x => (clip_deriv m x).differentiableAt)).measurable.comp hm
  have hcm (m n : ℕ) : Measurable (fun y => cut m n E y) :=
    (radialSmoothCutoff_contDiff (E:=Y) (rad_pos n)).continuous.measurable.mul (hclip m)
  have hci (m n : ℕ) : Integrable (fun y => (cut m n E y)^2) law := by
    apply (integrable_const ((rad m)^2)).mono' ((hcm m n).pow_const 2).aestronglyMeasurable
    apply ae_of_all;intro y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hchi := radialSmoothCutoff_mem_Icc (rad n) y
    have hval : |cut m n E y|≤rad m := by
      rw [cut,abs_mul,abs_of_nonneg hchi.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hchi.2).trans (clip_bounds m _).1
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hval 2
  have hr : Tendsto rad atTop atTop := tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hpass (m : ℕ) : Integrable (fun y => (clip m (E y))^2) law ∧
      (∫ y,(clip m (E y))^2 ∂law)≤C := by
    apply fatou_of_integral_bounds (gn:=fun n y => (cut m n E y)^2)
      (L:=fun n => C+(rad m)^2*Vw/(rad n)^2) ((hclip m).pow_const 2)
      (hci m) (fun n => (hcm m n).pow_const 2) (fun _=>sq_nonneg _) (fun _ _=>sq_nonneg _)
    · intro y
      apply tendsto_const_nhds.congr'
      filter_upwards [cutoff_pointwise_eventually (fun y=>clip m (E y)) y] with n hn
      exact congrArg (fun a : ℝ => a^2) hn.self_of_nhds.symm
    · have hpow := (tendsto_pow_atTop (n:=2) (by decide : (2:ℕ)≠0) : Tendsto (fun x : ℝ => x^2) atTop atTop).comp hr
      simpa only [add_zero,Function.comp_apply] using
        (tendsto_const_nhds (x:=C)).add ((tendsto_const_nhds (x:=(rad m)^2*Vw)).div_atTop hpow)
    · exact h m
  apply fatou_of_integral_bounds (gn:=fun m y => (clip m (E y))^2) (L:=fun _ => C)
    (hm.pow_const 2) (fun m => (hpass m).1) (fun m => (hclip m).pow_const 2)
    (fun _=>sq_nonneg _) (fun _ _=>sq_nonneg _) (fun y => (clip_limit (E y)).pow 2)
    tendsto_const_nhds (fun m => (hpass m).2)

end
end ColdStartV13.VisitCoefficientTruncation
#print axioms ColdStartV13.VisitCoefficientTruncation.clip_limit
#print axioms ColdStartV13.VisitCoefficientTruncation.cut_energy
#print axioms ColdStartV13.VisitCoefficientTruncation.recover_energy
