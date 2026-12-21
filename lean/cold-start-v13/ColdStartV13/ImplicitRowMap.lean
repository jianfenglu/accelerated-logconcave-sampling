import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ColdStartV13.ForceTestedFrechet
import ColdStartV13.GainFieldLipschitz

open private ColdStartV13.GainFieldLipschitz.gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz

/-!
# Actual finite coupled implicit row map in Appendix A

For a finite row family and a signed scalar interaction matrix, the
manuscript's fixed point `Y_i=d_i+∑ⱼ aᵢⱼ fⱼ(Yⱼ)` is the inverse of
the map Id minus the feedback. The row bound gives the contraction
with the product maximum norm. Smoothness uses the inverse theorem
at the actual fixed point, not differentiability of a chosen approximation.
-/

namespace ColdStartV13.ImplicitRowMap

open Filter Function Set
open scoped ContDiff Topology BigOperators

noncomputable section

variable {ι E X : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The manuscript feedback, allowing signed row coefficients. -/
def feedback (A : ι → ι → ℝ) (f : ι → E → E) (v : ι → E) : ι → E :=
  fun i => ∑ j, A i j • f j (v j)

/-- The residual equation with the source right side removed. -/
def residual (A : ι → ι → ℝ) (f : ι → E → E) (v : ι → E) : ι → E :=
  v - feedback A f v

theorem feedback_lipschitz (A : ι → ι → ℝ) (f : ι → E → E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j))
    (hrow : ∀ i, ∑ j, |A i j| ≤ (L : ℝ)) :
    LipschitzWith (a*L) (feedback A f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [dist_eq_norm, NNReal.coe_mul]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  change ‖(∑ j, A i j • f j (x j)) - ∑ j, A i j • f j (y j)‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∑ j, ‖A i j • (f j (x j)-f j (y j))‖ := norm_sum_le _ _
    _ ≤ ∑ j, |A i j| * ((a:ℝ)*‖x-y‖) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact ((hf j).norm_sub_le (x j) (y j)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) j) a.coe_nonneg)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      calc
        _ ≤ (L:ℝ)*((a:ℝ)*‖x-y‖) := mul_le_mul_of_nonneg_right (hrow i) (by positivity)
        _ = _ := by ring

private theorem mapping_contracts (A : ι → ι → ℝ) (f : ι → E → E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hsmall : a*L<1) (d : ι → E) :
    ContractingWith (a*L) (fun v => d+feedback A f v) := by
  refine ⟨hsmall, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [dist_add_left]
  exact (feedback_lipschitz A f hf hrow).dist_le_mul x y

variable [CompleteSpace E]

/-- The unique actual finite row solution at right-hand side `d`. -/
def solve (A : ι → ι → ℝ) (f : ι → E → E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hsmall : a*L<1) (d : ι → E) : ι → E :=
  ContractingWith.fixedPoint _ (mapping_contracts A f hf hrow hsmall d)

theorem solve_eq (A : ι → ι → ℝ) (f : ι → E → E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hsmall : a*L<1) (d : ι → E) :
    solve A f hf hrow hsmall d = d+feedback A f (solve A f hf hrow hsmall d) :=
  (mapping_contracts A f hf hrow hsmall d).fixedPoint_isFixedPt.eq.symm

theorem solve_residual (A : ι → ι → ℝ) (f : ι → E → E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hsmall : a*L<1) (v : ι → E) :
    solve A f hf hrow hsmall (residual A f v) = v := by
  symm
  apply (mapping_contracts A f hf hrow hsmall (residual A f v)).fixedPoint_unique
  change (v - feedback A f v) + feedback A f v = v
  exact sub_add_cancel _ _

theorem residual_solve (A : ι → ι → ℝ) (f : ι → E → E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hsmall : a*L<1) (d : ι → E) :
    residual A f (solve A f hf hrow hsmall d) = d :=
  sub_eq_iff_eq_add.mpr (solve_eq A f hf hrow hsmall d)

omit [CompleteSpace E] in
theorem feedback_contDiff (A : ι → ι → ℝ) (f : ι → E → E) {n : ℕ∞ω}
    (hf : ∀ j, ContDiff ℝ n (f j)) : ContDiff ℝ n (feedback A f) := by
  refine contDiff_pi.mpr fun i => ?_
  unfold feedback
  exact ContDiff.sum (fun j _ => (hf j |>.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) j).contDiff)).const_smul (A i j))

/-- All smooth orders of the actual fixed point, not an implicit smoothness
hypothesis. The derivative invertibility is obtained from the exact row
Lipschitz bound and the Neumann series. -/
theorem solve_contDiff (A : ι → ι → ℝ) (f : ι → E → E) {a L : NNReal} {n : ℕ∞ω}
    (hf : ∀ j, LipschitzWith a (f j)) (hsf : ∀ j, ContDiff ℝ n (f j)) (hn : n ≠ 0)
    (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ)) (hsmall : a*L<1) :
    ContDiff ℝ n (solve A f hf hrow hsmall) := by
  apply contDiff_iff_contDiffAt.mpr
  intro d
  let v := solve A f hf hrow hsmall d
  let B := fderiv ℝ (feedback A f) v
  have hfb := feedback_contDiff A f hsf
  have hder : HasFDerivAt (feedback A f) B v :=
    (hfb.differentiable hn v).hasFDerivAt
  have hnb : ‖B‖ < 1 := (hder.le_of_lipschitz (feedback_lipschitz A f hf hrow)).trans_lt hsmall
  let e : (ι→E) ≃L[ℝ] (ι→E) := ContinuousLinearEquiv.ofUnit (isUnit_one_sub_of_norm_lt_one hnb).unit
  have he : (e : (ι→E) →L[ℝ] (ι→E)) = 1 - B := (isUnit_one_sub_of_norm_lt_one hnb).unit_spec
  have hres : HasFDerivAt (residual A f) (e : (ι→E) →L[ℝ] (ι→E)) v := by
    rw [he]
    exact (hasFDerivAt_id v).sub hder
  have hRc : ContDiffAt ℝ n (residual A f) v := (contDiff_id.sub hfb).contDiffAt
  have hu := (hRc.hasStrictFDerivAt' hres hn).localInverse_unique
    (g := solve A f hf hrow hsmall)
    (Eventually.of_forall (solve_residual A f hf hrow hsmall))
  have hs := (hRc.to_localInverse hres hn).congr_of_eventuallyEq hu
  exact (residual_solve A f hf hrow hsmall d) ▸ hs

/-- The physical displacement as a function of the prescribed right side. -/
def displacement (A : ι → ι → ℝ) (f : ι → E → E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hsmall : a*L<1) (d : ι → E) : ι → E :=
  feedback A f (solve A f hf hrow hsmall d)

theorem solve_dist_bound (A : ι → ι → ℝ) (f : ι → E → E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hsmall : a*L<1) (x y : ι → E) :
    ‖solve A f hf hrow hsmall x-solve A f hf hrow hsmall y‖ ≤
      ‖x-y‖ / (1-(a:ℝ)*(L:ℝ)) := by
  let S := solve A f hf hrow hsmall
  have h : (a:ℝ)*(L:ℝ)<1 := by exact_mod_cast hsmall
  have hf' := (feedback_lipschitz A f hf hrow).norm_sub_le (S x) (S y)
  have hcomp : S x-S y = (x-y)+(feedback A f (S x)-feedback A f (S y)) := by
    calc
      _ = (x+feedback A f (S x))-(y+feedback A f (S y)) :=
        congrArg₂ (·-·) (solve_eq A f hf hrow hsmall x) (solve_eq A f hf hrow hsmall y)
      _ = _ := by abel
  have hn : ‖S x-S y‖ ≤ ‖x-y‖ + ((a:ℝ)*(L:ℝ))*‖S x-S y‖ := by
    calc
      _ = ‖(x-y)+(feedback A f (S x)-feedback A f (S y))‖ := congrArg norm hcomp
      _ ≤ ‖x-y‖+‖feedback A f (S x)-feedback A f (S y)‖ := norm_add_le _ _
      _ ≤ _ := by exact add_le_add_right (by simpa only [NNReal.coe_mul] using hf') _
  apply (le_div_iff₀ (sub_pos.mpr h)).mpr
  linarith

/-- The actual first derivative recursion: the Fréchet derivative of Δ
is `D(feedback)(Y) ⋅ (Id + DΔ)`. This is a differentiated fixed-point
identity for the present solution, not a proposed recurrence. -/
theorem displacement_fderiv_eq (A : ι → ι → ℝ) (f : ι → E → E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hsf : ∀ j, ContDiff ℝ 1 (f j))
    (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ)) (hsmall : a*L<1) (x : ι → E) :
    let Δ := displacement A f hf hrow hsmall
    let Y := solve A f hf hrow hsmall
    fderiv ℝ Δ x =
      (fderiv ℝ (feedback A f) (Y x)).comp (1 + fderiv ℝ Δ x) := by
  intro Δ Y
  have hY := solve_contDiff A f hf hsf one_ne_zero hrow hsmall
  have hF := feedback_contDiff A f hsf
  have hΔ : ContDiff ℝ 1 Δ := hF.comp hY
  have he : Y = fun d => d+Δ d := funext (solve_eq A f hf hrow hsmall)
  have hDY : HasFDerivAt Y (1 + fderiv ℝ Δ x) x := by
    rw [he]
    exact (hasFDerivAt_id x).add (hΔ.differentiable_one x).hasFDerivAt
  exact ((hF.differentiable_one (Y x)).hasFDerivAt.comp x hDY).fderiv

open MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianConvolution ColdStartV13.GainFieldLipschitz
open ColdStartV13.SmoothGibbsCurvature ColdStartV13.ForceTestedFrechet

variable {ωs : Type*} [Fintype ωs] [DecidableEq ωs]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For actual v13 posterior force rows at fixed positive Gaussian
widths, the source coupled equation has a globally defined and smooth
solution. This only asserts regularity of the spatial implicit map, not
higher-order anisotropic derivative estimates. -/
theorem v13_actual_implicit_rows {U : V ωs → ℝ} {κ : ℝ} {a L : NNReal}
    (hk : 1 ≤ κ) (ha : 0<a) (hsc : StrongConvexOn univ κ⁻¹ U) (hU : ContDiff ℝ 1 U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ωs) (hmode : ∀ x, U x₀≤U x)
    (r : ι → ℝ) (hr : ∀ j, 0<r j) (hr1 : ∀ j, r j≤1)
    (A : ι → ι → ℝ) (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ)) (hsmall : a*L<1)
    (d : X → (ι → V ωs)) (hd : ContDiff ℝ ω d) :
    let F := scaledPotential U a
    ∃ Y : X → (ι → V ωs), ContDiff ℝ ω Y ∧
      ∀ x i, Y x i = d x i + ∑ j, A i j • ForceMixing.meanForce (gibbs F) F (r j) (Y x j) := by
  intro F
  have ha' : (0:ℝ)<a := ha
  have hU' := hU.differentiable_one
  have hGL := lipschitz_scaled_gradient hU' hLip a
  have hL : LipschitzWith a (fderiv ℝ F) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [dist_eq_norm, gradient, ← map_sub, LinearIsometryEquiv.norm_map] using hGL.norm_sub_le x y
  have hm : 0 < κ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hk)
  let S : V ωs →L[ℝ] V ωs := Real.sqrt (a:ℝ) • ContinuousLinearMap.id ℝ (V ωs)
  have hF : ContDiff ℝ 1 F := hU.comp S.contDiff
  have hZ : Integrable (fun z => Real.exp (-F z)) volume :=
    scaled_integrable ha' (gibbs_integrable_of_mode hm hsc hU.continuous x₀ hmode)
  let μ := gibbs F
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let f := fun j => gradient (smoothedPotential μ (r j))
  have hf (j : ι) : LipschitzWith a (f j) :=
    ColdStartV13.GainFieldLipschitz.gradient_lipschitz_of_bounds (smoothedPotential_contDiff μ (hr j))
      (show 0 ≤ (a:ℝ)/(κ+a) by positivity) ha'.le
      (v13_normalized_posterior_curvature hk ha' (hr j) (hr1 j) hsc hU' hLip x₀ hmode).2.1
  have hsf (j : ι) : ContDiff ℝ ω (f j) := by
    have hφ : ContDiff ℝ ω (smoothedPotential μ (r j)) := by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      simpa only [zero_add] using
        (shiftedPotential_analytic μ F ha hF hL (hr j) 0 y).contDiffAt
    change ContDiff ℝ ω ((toDual ℝ (V ωs)).symm ∘ fderiv ℝ (smoothedPotential μ (r j)))
    exact (toDual ℝ (V ωs)).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hφ.fderiv_right (by simp))
  let Y : X → (ι → V ωs) := solve A f hf hrow hsmall ∘ d
  refine ⟨Y, (solve_contDiff A f hf hsf (by simp) hrow hsmall).comp hd, ?_⟩
  intro x i
  have he := congrFun (solve_eq A f hf hrow hsmall (d x)) i
  change Y x i = d x i + ∑ j, A i j • f j (Y x j) at he
  have heq j z : f j z = ForceMixing.meanForce μ F (r j) z :=
    (ForceMixing.meanForce_eq_gradient_smoothed hF hGL hZ (hr j) z).symm
  simpa only [heq] using he

end
end ColdStartV13.ImplicitRowMap
