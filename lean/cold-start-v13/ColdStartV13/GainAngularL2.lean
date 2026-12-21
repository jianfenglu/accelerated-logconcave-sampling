import ColdStartV13.GainAngularAdjoint
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Dimension-free second moment of the true angular slope tested on one
output direction. This is the first Gaussian Sobolev control, not the
arbitrary-order Appendix A bootstrap. -/

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead
open ColdStartV13.GainActualForwardClock ColdStartV13.GainFirstBounds
open ColdStartV13.GainMixedForwardClock ColdStartV13.GainSkewScalar
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing

namespace ColdStartV13.GainAngularL2

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem stdGaussian_inner_square (v : E) :
    (∫ z, (inner ℝ v z)^2 ∂stdGaussian E) = ‖v‖^2 := by
  let X := innerSL ℝ v
  let ν := stdGaussian E
  have hMean : (∫ z, X z ∂ν) = 0 := integral_strongDual_stdGaussian X
  have hc := variance_dual_stdGaussian X
  rw [variance_eq_integral X.continuous.aemeasurable,hMean] at hc
  simpa only [X,innerSL_apply_apply,sub_zero,innerSL_apply_norm] using hc

/-- Conditioning on the first row gives the exact tested second moment
of a Gaussian-linear angular mark. Only a bound on this tested column,
not an operator or Hilbert–Schmidt bound on the full tensor, is needed. -/
theorem independent_row_test_square (T : E→E→L[ℝ]E) (hT : Continuous T)
    (v : E) (B : ℝ)
    (hCol : ∀ w, ‖ContinuousLinearMap.adjoint (T w) v‖ ≤ B) :
    (∫ p, (inner ℝ (T p.1 p.2) v)^2 ∂((stdGaussian E).prod (stdGaussian E))) =
      ∫ w, ‖ContinuousLinearMap.adjoint (T w) v‖^2 ∂stdGaussian E := by
  let ν := stdGaussian E
  let C := fun (w : E) => ContinuousLinearMap.adjoint (T w) v
  let f := fun (p : E×E) => (inner ℝ (T p.1 p.2) v)^2
  have hC : Continuous C := (ContinuousLinearMap.adjoint.continuous.comp hT).clm_apply continuous_const
  have hf : Continuous f := (((hT.comp continuous_fst).clm_apply continuous_snd).inner continuous_const).pow _
  have hs : Integrable (fun z : E => ‖z‖^2) ν :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp (IsGaussian.memLp_two_id : MemLp (id : E→E) 2 ν)
  have hDom : Integrable (fun p : E×E => B^2 * ‖p.2‖^2) (ν.prod ν) := by
    exact (measurePreserving_snd.integrable_comp_of_integrable hs).const_mul _
  have hRep (p : E×E) : f p = (inner ℝ (C p.1) p.2)^2 := by
    change (inner ℝ (T p.1 p.2) v)^2 = (inner ℝ (C p.1) p.2)^2
    apply congrArg (fun z : ℝ => z^2)
    exact (ContinuousLinearMap.adjoint_inner_right (T p.1) p.2 v).symm.trans
      (real_inner_comm (C p.1) p.2)
  have hI : Integrable f (ν.prod ν) := hDom.mono' hf.aestronglyMeasurable (ae_of_all _ fun p => by
    have h := (norm_inner_le_norm (𝕜:=ℝ) (C p.1) p.2).trans
      (mul_le_mul_of_nonneg_right (hCol p.1) (norm_nonneg _))
    rw [hRep,Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
    simpa only [Real.norm_eq_abs,sq_abs] using
      (pow_le_pow_left₀ (norm_nonneg _) h 2))
  change (∫ p, f p ∂(ν.prod ν)) = ∫ w, ‖C w‖^2 ∂ν
  rw [integral_prod _ hI]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  simp_rw [hRep]
  exact stdGaussian_inner_square (C w)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem adjoint_col_le {T : E→L[ℝ]E} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ g, ‖T g‖ ≤ B*‖g‖) (v : E) :
    ‖ContinuousLinearMap.adjoint T v‖ ≤ B*‖v‖ := by
  have hT : ‖T‖ ≤ B := T.opNorm_le_bound hB h
  have hTd : ‖ContinuousLinearMap.adjoint T‖ = ‖T‖ :=
    ContinuousLinearMap.adjoint.norm_map T
  exact ((ContinuousLinearMap.adjoint T).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hTd ▸ hT) (norm_nonneg _))

set_option maxHeartbeats 800000 in
/-- One tested angular derivative has a dimension-free Gaussian L² bound
for the actual normalized target and ordered two-gain path, with scale
`r a (1+a(rt)^2)`. Compare Appendix A (reg:jets) at angle zero. -/
theorem v13_angular_tested_second_moment {U : E→ℝ} {κ a r s b : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1) (hb : s < b)
    (A : ℝ→ℝ→E→E→E)
    (hAC : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (hAe : ∀ t ∈ Icc 0 s, ∀ θ x w, A t (-θ) x w = A t θ x w)
    (hAxis : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u 0 x w)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r x t (A t 0 x w))
      (Icc 0 s) t)
    (x : E) {t : ℝ} (ht : t ∈ Icc 0 s) (v : E) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    (∫ p, (inner ℝ (deriv (orderedForce A f r x p.1 p.2 t) 0) v)^2 ∂Γ) ≤
      (r*a*(1+a*(r*t)^2))^2*‖v‖^2 := by
  intro F f Γ
  let ν := stdGaussian E
  let q := r*Real.sqrt (1-t^2)
  let P := fun p : E×E => f q (p.1+(r*t) • A t 0 p.1 p.2)
  let T := fun w => r • fderiv ℝ (fun y => P (y,w)) x
  let K := r*a*(1+a*(r*t)^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hq : 0 < q := by
    apply mul_pos hr (Real.sqrt_pos.mpr _)
    nlinarith [mul_pos (show 0 < 1-t from sub_pos.mpr (ht.2.trans_lt hs1))
      (show 0 < 1+t by linarith [ht.1])]
  have hfc : ContDiff ℝ 1 (f q) := by
    rw [← contDiffOn_univ]
    have h : ContDiff ℝ 1 (fun y : E => (q,y)) := contDiff_const.prodMk contDiff_id
    have h' : MapsTo (fun y : E => (q,y)) Set.univ (Ioi (0:ℝ) ×ˢ (Set.univ : Set E)) :=
      fun _ _ => ⟨hq,mem_univ _⟩
    have hh := hf.comp h.contDiffOn h'
    exact hh
  have hAA (t : ℝ) (ht : t ∈ Icc 0 s) : ContDiff ℝ 2 (fun p : E×E => A t 0 p.1 p.2) :=
    v13_axis_path_spatialC2 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
      (fun t x w => A t 0 x w) (hA₀ 0) hAxis t ht
  have hP : ContDiff ℝ 1 P := hfc.comp
    (contDiff_fst.add (contDiff_const.smul ((hAA t ht).of_le (by norm_num))))
  have hT : Continuous T := by
    have hEq (w : E) : T w = r • (fderiv ℝ P (x,w)).comp (ContinuousLinearMap.inl ℝ E E) := by
      rw [show T w = r • fderiv ℝ (fun y => P (y,w)) x from rfl,
        center_partial_is_block P x w (hP.differentiable one_ne_zero (x,w))]
    rw [show T = fun w => r • (fderiv ℝ P (x,w)).comp (ContinuousLinearMap.inl ℝ E E) from funext hEq]
    have hc : Continuous (fun w : E => (x,w)) := continuous_const.prodMk continuous_id
    have hD : Continuous (fun w : E => fderiv ℝ P (x,w)) :=
      (contDiff_one_iff_fderiv.mp hP).2.comp hc
    have hR : Continuous (fun _ : E => ContinuousLinearMap.inl ℝ E E) := continuous_const
    exact (continuous_const (y:=r)).smul (hD.clm_comp hR)
  have hA₁ (u : ℝ) (hu : u ∈ Icc 0 s) (w : E) :
      Differentiable ℝ (fun y => A u 0 y w) :=
    ((hAA u hu).comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
  have hB (w g : E) : ‖T w g‖ ≤ K*‖g‖ :=
    v13_angular_force_slope_norm_bound hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
      (fun t x w => A t 0 x w) (hA₀ 0) hAxis hA₁ t ht x w g
  have hC (w : E) : ‖ContinuousLinearMap.adjoint (T w) v‖ ≤ K*‖v‖ :=
    adjoint_col_le hK (hB w) v
  have hJet (p : E×E) : deriv (orderedForce A f r x p.1 p.2 t) 0 = T p.1 p.2 :=
    (ordered_force_hasDerivAt A f hr hs hs1 hb hf hAC hA₀ hAe ht x p.1 p.2).deriv
  simp_rw [hJet]
  rw [independent_row_test_square T hT v (K*‖v‖) hC]
  have hqC : Continuous (fun w : E => ‖ContinuousLinearMap.adjoint (T w) v‖^2) :=
    ((ContinuousLinearMap.adjoint.continuous.comp hT).clm_apply continuous_const).norm.pow _
  have hPt (w : E) : ‖ContinuousLinearMap.adjoint (T w) v‖^2 ≤ (K*‖v‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hC w) 2
  have hPt' : ∀ᵐ w ∂ν, ‖‖ContinuousLinearMap.adjoint (T w) v‖^2‖ ≤ (K*‖v‖)^2 := by
    refine ae_of_all _ (fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hPt w
  have hIntB : Integrable (fun _ : E => (K*‖v‖)^2) ν := integrable_const _
  have hInt : Integrable (fun w : E => ‖ContinuousLinearMap.adjoint (T w) v‖^2) ν :=
    hIntB.mono' hqC.aestronglyMeasurable hPt'
  have hI := integral_mono hInt hIntB hPt
  exact hI.trans_eq (by simp [mul_pow,K])

end
end ColdStartV13.GainAngularL2
