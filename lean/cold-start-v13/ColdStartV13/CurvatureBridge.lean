import Mathlib.Analysis.Convex.Strong
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing a regularity assumption in the posterior-curvature argument

V13 §3, Eq. (hessian). Use symmetric differences to express curvature
without presuming that the prior potential has a Hessian everywhere.
They commute with mollification and are closed under pointwise limits.
The Gaussian transform below is *unnormalized* on the prior side: a
normalization constant disappears from every symmetric difference.
-/

namespace ColdStartV13.CurvatureBridge

open MeasureTheory Filter
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]
variable {U : E → ℝ} {m L : ℝ}

/-- Centered second increment; subtracting a constant has no effect. -/
def diff₂ (U : E → ℝ) (x v : E) : ℝ := U (x + v) + U (x - v) - 2 * U x

/-- Unscaled, two-sided curvature inequalities. -/
def Bounds (U : E → ℝ) (m L : ℝ) : Prop :=
  ∀ x v, m * ‖v‖^2 ≤ diff₂ U x v ∧ diff₂ U x v ≤ L * ‖v‖^2

theorem bounds_of_quadratic_remainder [NormedSpace ℝ E] (D : E → E →L[ℝ] ℝ)
    (h : ∀ x v, m / 2 * ‖v‖^2 ≤ U (x + v) - U x - D x v ∧
      U (x + v) - U x - D x v ≤ L / 2 * ‖v‖^2) : Bounds U m L := by
  intro x v
  have h₁ := h x v
  have h₂ := h x (-v)
  rw [norm_neg, ← sub_eq_add_neg, map_neg] at h₂
  unfold diff₂
  constructor <;> linarith

theorem Bounds.limit {u : ℕ → E → ℝ} (h : ∀ n, Bounds (u n) m L)
    (hl : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (U x))) : Bounds U m L := by
  intro x v
  have ht : Tendsto (fun n => diff₂ (u n) x v) atTop (𝓝 (diff₂ U x v)) :=
    ((hl (x + v)).add (hl (x - v))).sub (tendsto_const_nhds.mul (hl x))
  exact ⟨ge_of_tendsto ht (Eventually.of_forall (fun n => (h n x v).1)),
    le_of_tendsto ht (Eventually.of_forall (fun n => (h n x v).2))⟩

section Approximation

variable [MeasurableSpace E] {μ : Measure E} {g : E → ℝ}

/-- Ordinary convolution with a mollifier of total mass one. -/
def mollify (μ : Measure E) (g U : E → ℝ) (x : E) : ℝ :=
  ∫ z, g z * U (x - z) ∂μ

theorem Bounds.mollified (h : Bounds U m L) (hg : ∀ z, 0 ≤ g z)
    (hgi : Integrable g μ) (hgm : ∫ z, g z ∂μ = 1)
    (hi : ∀ x, Integrable (fun z => g z * U (x - z)) μ) :
    Bounds (CurvatureBridge.mollify μ g U) m L := by
  intro x v
  let F := fun x z => g z * U (x - z)
  let d := fun z => (F (x + v) z + F (x - v) z) - 2 * F x z
  have hd : Integrable d μ := ((hi _).add (hi _)).sub ((hi _).const_mul 2)
  have hd' : diff₂ (CurvatureBridge.mollify μ g U) x v = ∫ z, d z ∂μ := by
    unfold diff₂ CurvatureBridge.mollify d F
    rw [← integral_add (hi _) (hi _), ← integral_const_mul]
    exact (integral_sub ((hi (x + v)).add (hi (x - v))) ((hi x).const_mul 2)).symm
  have hd'' (z) : d z = g z * diff₂ U (x - z) v := by
    unfold d F diff₂
    rw [show x + v - z = x - z + v by abel, show x - v - z = x - z - v by abel]
    ring
  rw [hd']
  constructor
  · have hm := integral_mono (hgi.mul_const (m * ‖v‖^2)) hd
      (fun z => (mul_le_mul_of_nonneg_left (h (x - z) v).1 (hg z)).trans_eq (hd'' z).symm)
    simpa only [integral_mul_const, hgm, one_mul] using hm
  · have hL := integral_mono hd (hgi.mul_const (L * ‖v‖^2))
      (fun z => (hd'' z).trans_le (mul_le_mul_of_nonneg_left (h (x - z) v).2 (hg z)))
    simpa only [integral_mul_const, hgm, one_mul] using hL

/-- Negative log of the unnormalized Gaussian convolution at variance η. -/
def gaussPotential (μ : Measure E) (C η : ℝ) (U : E → ℝ) (y : E) : ℝ :=
  -Real.log (C * ∫ x, Real.exp (-U x - ‖y-x‖^2 / (2*η)) ∂μ)

theorem gaussPotential_tendsto {u : ℕ → E → ℝ} {C η : ℝ}
    (hl : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (U x)))
    (hU : ∀ n x, U x ≤ u n x) (y : E)
    (hmeas : ∀ n, AEStronglyMeasurable
      (fun x => Real.exp (-u n x - ‖y-x‖^2 / (2*η))) μ)
    (hi : Integrable (fun x => Real.exp (-U x - ‖y-x‖^2 / (2*η))) μ)
    (hpos : C * (∫ x, Real.exp (-U x - ‖y-x‖^2 / (2*η)) ∂μ) ≠ 0) :
    Tendsto (fun n => gaussPotential μ C η (u n) y) atTop
      (𝓝 (gaussPotential μ C η U y)) := by
  have ht : Tendsto (fun n => ∫ x, Real.exp (-u n x - ‖y-x‖^2 / (2*η)) ∂μ) atTop
      (𝓝 (∫ x, Real.exp (-U x - ‖y-x‖^2 / (2*η)) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence _ hmeas hi
    · intro n
      refine Eventually.of_forall (fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (sub_le_sub (neg_le_neg (hU n x)) le_rfl)
    · exact Eventually.of_forall (fun x => ((hl x).neg.sub tendsto_const_nhds).rexp)
  exact ((tendsto_const_nhds.mul ht).log hpos).neg

end Approximation

section Hessian

variable [NormedSpace ℝ E]

/-- Genuine diagonal Hessian inequalities, used only for the smoother potentials. -/
def HessianBounds (U : E → ℝ) (m L : ℝ) : Prop :=
  ∀ x v : E, m * ‖v‖^2 ≤ fderiv ℝ (fderiv ℝ U) x v v ∧
    fderiv ℝ (fderiv ℝ U) x v v ≤ L * ‖v‖^2

private theorem scalarCriterion {F G H : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (G t) t) (hG : ∀ t, HasDerivAt G (H t) t)
    (hf : F 0 = 0) (hg : G 0 = 0) :
    Tendsto (fun t => F t / t^2) (𝓝[≠] 0) (𝓝 (H 0 / 2)) ∧
    ∃ z : ℝ, F 1 = H z / 2 := by
  have hsq (t : ℝ) : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
    simpa [sq, two_mul] using! (hasDerivAt_id' t).mul (hasDerivAt_id' t)
  constructor
  · have hqt : Tendsto (fun t => G t / (2*t)) (𝓝[≠] 0) (𝓝 (H 0 / 2)) := by
      have ht := (hasDerivAt_iff_tendsto_slope_zero.mp (hG 0)).div_const 2
      refine ht.congr' (Eventually.of_forall (fun t => ?_))
      simp only [zero_add, hg, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_inv]
      ring
    have hf0 := (hF 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hs0 := (hsq 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [hf] at hf0
    norm_num at hs0
    refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hF)
      (Eventually.of_forall hsq) ?_ hf0 hs0 hqt
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) ht
  · obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F G zero_lt_one
      (fun t _ => (hF t).continuousAt.continuousWithinAt) (fun t _ => hF t)
      (fun t => t^2) (fun t => 2*t)
      (fun t _ => (hsq t).continuousAt.continuousWithinAt) (fun t _ => hsq t)
    obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope G H hc.1
      (fun t _ => (hG t).continuousAt.continuousWithinAt) (fun t _ => hG t)
    refine ⟨z, ?_⟩
    rw [hg, sub_zero, sub_zero, eq_div_iff hc.1.ne'] at hz
    norm_num [hf] at he
    apply mul_right_cancel₀ hc.1.ne'
    linarith

set_option backward.isDefEq.respectTransparency false in
/-- On a twice differentiable function the increment and Hessian criteria
are equivalent, with exactly the same constants in either direction. -/
theorem bounds_iff_hessian (hd : Differentiable ℝ U)
    (hdd : Differentiable ℝ (fderiv ℝ U)) :
    Bounds U m L ↔ HessianBounds U m L := by
  let B := fun (x v : E) => fderiv ℝ (fderiv ℝ U) x v v
  have hline (x v : E) :
      Tendsto (fun t : ℝ => diff₂ U x (t • v) / t^2) (𝓝[≠] 0) (𝓝 (B x v)) ∧
      ∃ z : ℝ, diff₂ U x v = (B (x + z • v) v + B (x - z • v) v) / 2 := by
    let F := fun t : ℝ => diff₂ U x (t • v)
    let G := fun t : ℝ => fderiv ℝ U (x + t • v) v - fderiv ℝ U (x - t • v) v
    let H := fun t : ℝ => B (x + t • v) v + B (x - t • v) v
    have hp (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hm (t : ℝ) : HasDerivAt (fun s : ℝ => x - s • v) (-v) t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_sub x
    have hF (t : ℝ) : HasDerivAt F (G t) t := by
      have h₁ := (hd _).hasFDerivAt.comp_hasDerivAt t (hp t)
      have h₂ := (hd _).hasFDerivAt.comp_hasDerivAt t (hm t)
      simpa only [map_neg, sub_eq_add_neg, F, G, diff₂, Function.comp_def] using!
        (h₁.add h₂).sub_const (2 * U x)
    have hG (t : ℝ) : HasDerivAt G (H t) t := by
      have h₁ := ((hdd _).hasFDerivAt.comp_hasDerivAt t (hp t)).clm_apply
        (hasDerivAt_const t v)
      have h₂ := ((hdd _).hasFDerivAt.comp_hasDerivAt t (hm t)).clm_apply
        (hasDerivAt_const t v)
      simpa [G, H, B, Function.comp_def] using! h₁.sub h₂
    simpa [F, H, add_self_div_two] using scalarCriterion hF hG
      (by simp [F, diff₂, two_mul]) (by simp [G])
  constructor
  · intro h x v
    have hc : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        m*‖v‖^2 ≤ diff₂ U x (t • v)/t^2 ∧ diff₂ U x (t • v)/t^2 ≤ L*‖v‖^2 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t^2 := sq_pos_of_ne_zero ht
      have hw := h x (t • v)
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hw
      rw [le_div_iff₀ ht', div_le_iff₀ ht']
      constructor <;> linarith
    exact ⟨ge_of_tendsto (hline x v).1 (hc.mono fun _ ht => ht.1),
      le_of_tendsto (hline x v).1 (hc.mono fun _ ht => ht.2)⟩
  · intro h x v
    obtain ⟨z, hz⟩ := (hline x v).2
    rw [hz]
    unfold B
    constructor <;> linarith [h (x + z • v) v, h (x - z • v) v]

end Hessian

section SmoothApprox

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A symmetric bump gives a *one-sided* uniform approximation, not just
pointwise convergence. This is why unnormalized Gaussian integrands can
be dominated by the original integrand. -/
theorem Bounds.bump (h : Bounds U m L) (hU : Continuous U)
    (hm : 0 ≤ m) (hL : 0 ≤ L) (b : ContDiffBump (0 : E)) :
    let u := mollify μ (b.normed μ) U
    ContDiff ℝ 2 u ∧ HessianBounds u m L ∧
      ∀ x, U x ≤ u x ∧ u x ≤ U x + L * b.rOut^2 / 2 := by
  let g := b.normed μ
  let u := mollify μ g U
  have hgm : ∫ z, g z ∂μ = 1 := b.integral_normed
  have hgi : Integrable g μ := b.integrable_normed
  have hg : ∀ z, 0 ≤ g z := b.nonneg_normed
  have hc : Continuous g := b.continuous_normed
  have hk : HasCompactSupport g := b.hasCompactSupport_normed
  have hi (x : E) : Integrable (fun z => g z * U (x - z)) μ :=
    (hc.mul (hU.comp (continuous_const.sub continuous_id'))).integrable_of_hasCompactSupport
      (hk.mul_right (f' := fun z => U (x-z)))
  have hcd : ContDiff ℝ 2 u :=
    hk.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (n := 2) b.contDiff_normed hU.locallyIntegrable
  have hu : Bounds u m L := h.mollified hg hgi hgm hi
  refine ⟨hcd, (bounds_iff_hessian (hcd.differentiable (by norm_num))
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiable_one).mp hu, ?_⟩
  intro x
  have hj : Integrable (fun z => g z * U (x + z)) μ :=
    (hc.mul (hU.comp (continuous_const.add continuous_id'))).integrable_of_hasCompactSupport
      (hk.mul_right (f' := fun z => U (x+z)))
  have he : ∫ z, g z * U (x + z) ∂μ = u x := by
    simpa only [u, mollify, g, b.normed_neg, sub_neg_eq_add] using
      integral_neg_eq_self (fun z => g z * U (x - z)) μ
  let p := fun z => g z * U (x + z) + g z * U (x - z)
  have hp : Integrable p μ := hj.add (hi x)
  have hpair : ∫ z, p z ∂μ = u x + u x := by
    unfold p
    rw [integral_add hj (hi x), he]
    rfl
  have hlo : (fun z => g z * (2 * U x)) ≤ p := by
    intro z
    have hdiff := (mul_nonneg hm (sq_nonneg ‖z‖)).trans (h x z).1
    unfold diff₂ at hdiff
    unfold p
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hdiff) (hg z)
  have hhi : p ≤ (fun z => g z * (2 * U x + L * b.rOut^2)) := by
    intro z
    unfold p
    by_cases hz : g z = 0
    · simp [hz]
    have hz' : z ∈ Function.support (b.normed μ) := hz
    rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hz'
    have hdiff := (h x z).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg z) hz'.le 2) hL)
    unfold diff₂ at hdiff
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hdiff]) (hg z)
  have hl := integral_mono (hgi.mul_const _) hp hlo
  have hr := integral_mono hp (hgi.mul_const _) hhi
  rw [hpair, integral_mul_const, hgm, one_mul] at hl hr
  change U x ≤ u x ∧ u x ≤ U x + L * b.rOut^2 / 2
  constructor <;> linarith

include μ in
/-- Explicit smooth approximations with the exact, unrelaxed Hessian interval. -/
theorem Bounds.approx (h : Bounds U m L) (hU : Continuous U) (hm : 0 ≤ m) (hL : 0 ≤ L) :
    ∃ u : ℕ → E → ℝ, (∀ n, ContDiff ℝ 2 (u n)) ∧ (∀ n, HessianBounds (u n) m L) ∧
    (∀ n x, U x ≤ u n x) ∧ (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (U x))) := by
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let b := fun n : ℕ => (⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩ :
    ContDiffBump (0 : E))
  let u := fun n => mollify μ ((b n).normed μ) U
  have hb := fun n => h.bump μ hU hm hL (b n)
  refine ⟨u, fun n => (hb n).1, fun n => (hb n).2.1,
    fun n x => ((hb n).2.2 x).1, fun x => ?_⟩
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto (fun n => U x + L * (r n)^2 / 2) atTop (𝓝 (U x)) := by
    simpa using (((ht.pow 2).const_mul L).div_const 2).const_add (U x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun n => ((hb n).2.2 x).1) (fun n => ((hb n).2.2 x).2)

/-- Extension of a theorem for C² priors to nonsmooth Hessians. The
premise `hsmooth` is the precise smooth-prior result still required
upstream; no convergence of differentiated integrals is assumed. -/
theorem Bounds.gaussian (h : Bounds U m L) (hU : Continuous U)
    (hm : 0 ≤ m) (hL : 0 ≤ L) (hi : Integrable (fun x => Real.exp (-U x)) μ)
    {C η lo hi' : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hsmooth : ∀ V : E → ℝ, ContDiff ℝ 2 V → HessianBounds V m L →
      ContDiff ℝ 2 (gaussPotential μ C η V) ∧
        HessianBounds (gaussPotential μ C η V) lo hi') :
    Bounds (gaussPotential μ C η U) lo hi' := by
  obtain ⟨u, hdu, hbu, hlu, htu⟩ := h.approx μ hU hm hL
  refine Bounds.limit (u := fun n => gaussPotential μ C η (u n)) ?_ ?_
  · intro n
    obtain ⟨hcd, hb⟩ := hsmooth _ (hdu n) (hbu n)
    exact (bounds_iff_hessian (hcd.differentiable (by norm_num))
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiable_one).mpr hb
  · intro y
    have hc (V : E → ℝ) (hV : Continuous V) :
        Continuous (fun x => Real.exp (-V x - ‖y - x‖^2 / (2*η))) :=
      (hV.neg.sub (((continuous_const.sub continuous_id').norm.pow 2).div_const _)).rexp
    have hy : Integrable (fun x => Real.exp (-U x - ‖y-x‖^2 / (2*η))) μ := by
      refine hi.mono' (hc U hU).aestronglyMeasurable (Eventually.of_forall (fun x => ?_))
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))
    have hp : 0 < ∫ x, Real.exp (-U x - ‖y-x‖^2 / (2*η)) ∂μ :=
      integral_pos_of_integrable_nonneg_nonzero (x := y) (hc U hU) hy
        (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'
    exact gaussPotential_tendsto htu hlu y
      (fun n => (hc _ (hdu n).continuous).aestronglyMeasurable) hy (mul_pos hC hp).ne'

end SmoothApprox

section Input

variable [NormedSpace ℝ E]

/-- V13's original assumptions suffice directly. No a.e. Hessian
representative or differentiability of the gradient is necessary. -/
theorem bounds_of_strongConvex_lipschitz (h : StrongConvexOn Set.univ m U)
    (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ L * ‖x-y‖) :
    Bounds U m L := by
  intro x v
  constructor
  · have hmid := h.2 (Set.mem_univ (x+v)) (Set.mem_univ (x-v))
      (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    change U ((1/2 : ℝ) • (x+v) + (1/2 : ℝ) • (x-v)) ≤
      (1/2) * U (x+v) + (1/2) * U (x-v) - 1/2 * (1/2) * (m/2 * ‖x+v-(x-v)‖^2) at hmid
    rw [show (1/2 : ℝ) • (x+v) + (1/2 : ℝ) • (x-v) = x by module,
      show x+v-(x-v) = (2 : ℝ) • v by module, norm_smul, Real.norm_of_nonneg (by norm_num)] at hmid
    unfold diff₂
    linarith
  · let F := fun t : ℝ => diff₂ U x (t • v)
    let G := fun t : ℝ => (fderiv ℝ U (x + t • v) - fderiv ℝ U (x - t • v)) v
    have hF (t : ℝ) : HasDerivAt F (G t) t := by
      have hp : HasDerivAt (fun s : ℝ => x + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      have hm : HasDerivAt (fun s : ℝ => x - s • v) (-v) t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_sub x
      have h₁ := (hd _).hasFDerivAt.comp_hasDerivAt t hp
      have h₂ := (hd _).hasFDerivAt.comp_hasDerivAt t hm
      simpa only [map_neg, sub_eq_add_neg, F, G, diff₂, Function.comp_def,
        add_apply, neg_apply] using!
        (h₁.add h₂).sub_const (2 * U x)
    have hsq (t : ℝ) : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
      simpa [sq, two_mul] using! (hasDerivAt_id' t).mul (hasDerivAt_id' t)
    obtain ⟨t, ht, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F G zero_lt_one
      (fun t _ => (hF t).continuousAt.continuousWithinAt) (fun t _ => hF t)
      (fun t => t^2) (fun t => 2*t)
      (fun t _ => (hsq t).continuousAt.continuousWithinAt) (fun t _ => hsq t)
    have h0 : F 0 = 0 := by simp [F, diff₂, two_mul]
    have h1 : F 1 = diff₂ U x v := by simp [F]
    norm_num [h0, h1] at he
    have ht' := ht.1
    have ht2 : 0 < 2*t := by positivity
    have hb := hLip (x + t • v) (x - t • v)
    rw [show x + t • v - (x - t • v) = (2*t) • v by module,
      norm_smul, Real.norm_of_nonneg ht2.le] at hb
    have hg : G t ≤ L * (2*t * ‖v‖) * ‖v‖ := by
      refine (le_abs_self (G t)).trans ?_
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    by_contra! hbad
    have hh := mul_lt_mul_of_pos_right hbad ht2
    linarith only [he, hg, hh]

/-- Pull the posterior potential back along the v13 spatial rescaling.
Adding a log-normalization constant does not affect the conclusion. -/
theorem Bounds.pullback {κ a r : ℝ} (ha : 0 ≤ a)
    (h : Bounds U (1 / (κ + a*r^2)) (1 / (1 + a*r^2))) (c : ℝ) :
    Bounds (fun x => U (Real.sqrt a • x) + c) (a / (κ + a*r^2)) (a / (1 + a*r^2)) := by
  intro x v
  have hb := h (Real.sqrt a • x) (Real.sqrt a • v)
  unfold diff₂ at hb ⊢
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha] at hb
  simp only [smul_add, smul_sub]
  simp only [div_eq_mul_inv] at hb ⊢
  constructor <;> linarith

/-- Apply the smooth-prior theorem at η = a r², not r².  The second
regularity premise is for the *Gaussian-smoothed output*, for which
Gaussian convolution regularity applies even to an arbitrary prior.
The constant c absorbs normalization of the prior and the change of scale. -/
theorem v13_posterior_curvature [FiniteDimensional ℝ E] [HasContDiffBump E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {κ a r C : ℝ} (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hC : 0 < C) (c : ℝ)
    (h : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (hi : Integrable (fun x => Real.exp (-U x)) μ)
    (hsmooth : ∀ V : E → ℝ, ContDiff ℝ 2 V → HessianBounds V κ⁻¹ 1 →
      ContDiff ℝ 2 (gaussPotential μ C (a*r^2) V) ∧
        HessianBounds (gaussPotential μ C (a*r^2) V) (1/(κ+a*r^2)) (1/(1+a*r^2)))
    (hpost : ContDiff ℝ 2 (fun y => gaussPotential μ C (a*r^2) U (Real.sqrt a • y) + c)) :
    HessianBounds (fun y => gaussPotential μ C (a*r^2) U (Real.sqrt a • y) + c)
      (a / (κ+a)) a := by
  have hk' : 0 < κ := lt_of_lt_of_le zero_lt_one hk
  have hb : Bounds U κ⁻¹ 1 := bounds_of_strongConvex_lipschitz h hd
    (fun x y => by rw [one_mul]; exact hLip x y)
  have hp := hb.gaussian μ hd.continuous (by positivity) zero_le_one hi hC
    (show 0 < a*r^2 by positivity) hsmooth
  have hq := hp.pullback ha.le c
  apply (bounds_iff_hessian (hpost.differentiable (by norm_num))
    (hpost.fderiv_right (m := 1) (by norm_num)).differentiable_one).mp
  intro x v
  have har : a*r^2 ≤ a := by
    have hrr : r^2 ≤ 1 := by nlinarith
    simpa using mul_le_mul_of_nonneg_left hrr ha.le
  have hlo : a/(κ+a) ≤ a/(κ+a*r^2) := by
    exact div_le_div_of_nonneg_left ha.le (by positivity) (add_le_add_right har _)
  have hhi : a/(1+a*r^2) ≤ a := by
    exact div_le_self ha.le (le_add_of_nonneg_right (by positivity))
  exact ⟨(mul_le_mul_of_nonneg_right hlo (sq_nonneg _)).trans (hq x v).1,
    (hq x v).2.trans (mul_le_mul_of_nonneg_right hhi (sq_nonneg _))⟩

end Input

end
end ColdStartV13.CurvatureBridge
