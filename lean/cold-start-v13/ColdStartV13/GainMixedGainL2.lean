import ColdStartV13.GainMixedGainOrigin
import ColdStartV13.GainBilinearGaussian
import ColdStartV13.GainHessianEnergy
import ColdStartV13.GainSkewFlow

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.GainMixedGainOrigin ColdStartV13.GainBilinearGaussian
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow ColdStartV13.GainHessianEnergy
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.V13PosteriorForce

namespace ColdStartV13.GainMixedGainL2

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private local instance : NormedAddCommGroup (V ι→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (V ι→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 1100000 in
/-- Dimension-free tested second moment of the actual mixed gain jet at the
origin of the ordered local gain legs, also after a stationary skew prefix.
The gain boundary uses the right derivative from the manuscript's clock.
An arbitrary .map-preserving prefix is sufficient for the estimate. -/
theorem v13_mixed_gain_origin_tested_square {U : V ι→ℝ} {κ a r s b : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1) (hb : s < b)
    (A : ℝ→ℝ→V ι→V ι→V ι)
    (hA : ContDiffOn ℝ 1 (fun p : AngleState (V ι) => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(V ι×V ι)))))
    (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (he : ∀ t ∈ Icc 0 s, ∀ θ x w, A t (-θ) x w = A t θ x w)
    (Ψ : (V ι×V ι)→(V ι×V ι))
    (hΨ : MeasurePreserving Ψ ((stdGaussian (V ι)).prod (stdGaussian (V ι)))
      ((stdGaussian (V ι)).prod (stdGaussian (V ι))))
    (x v : V ι) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let M := fun (p : V ι×V ι) => derivWithin
      (fun t => deriv (orderedForce A f r x (Ψ p).1 (Ψ p).2 t) 0) (Icc 0 s) 0
    (∫ p, (inner ℝ v (M p))^2 ∂((stdGaussian (V ι)).prod (stdGaussian (V ι)))) ≤
      (64*a*r^2) * observationHessian F r x v := by
  intro F f M
  let Γ := (stdGaussian (V ι)).prod (stdGaussian (V ι))
  let D := fderiv ℝ (fderiv ℝ (f r)) x
  let B := ((ContinuousLinearMap.compL ℝ (V ι) (V ι) ℝ) (innerSL ℝ v)).comp D
  have hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set (V ι))) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
  have h0 : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl,hs.le⟩
  have hM (p : V ι×V ι) : M p = (r^2) • D (Ψ p).1 (Ψ p).2 := by
    have h := ordered_force_mixedGain_zero A f hr hs hs1 hb hf hA hA₀ he x (Ψ p).1 (Ψ p).2
    exact h.derivWithin (uniqueDiffOn_Icc hs _ h0)
  let b₁ := fun p : V ι×V ι => (B p.1 p.2)^2
  have hB₁ : Continuous b₁ := ((B.continuous.comp continuous_fst).clm_apply continuous_snd).pow _
  have hPsi : (∫ p, b₁ (Ψ p) ∂Γ) = ∫ p, b₁ p ∂Γ := by
    have h := integral_map (μ:=Γ) hΨ.measurable.aemeasurable hB₁.aestronglyMeasurable
    rw [hΨ.map_eq] at h
    exact h.symm
  have hInt : (∫ p, (inner ℝ v (M p))^2 ∂Γ) =
      r^4 * (∑ i : ι, ∑ j : ι, (B (basisDir i) (basisDir j))^2) := by
    have hPt (p : V ι×V ι) : (inner ℝ v (M p))^2 = r^4 * b₁ (Ψ p) := by
      rw [hM,inner_smul_right]
      change (r^2 * B (Ψ p).1 (Ψ p).2)^2 = r^4 * _
      unfold b₁
      ring
    simp_rw [hPt]
    rw [integral_const_mul,hPsi,independent_bilinear_gaussian_square B]
  rw [hInt]
  let S : ℝ := ∑ i : ι, ∑ j : ι, (B (basisDir i) (basisDir j))^2
  let H := observationHessian F r x v
  have hH := ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature
    hk ha hr hr1 hsc (hU.differentiable one_ne_zero) hLip x₀ hmode
  have hH₀ : 0 ≤ H :=
    (show 0 ≤ a/(κ+a)*‖v‖^2 by positivity).trans (hH.2.1 x v).1
  have hS : 0 ≤ S := by unfold S; positivity
  have hHS : Real.sqrt S ≤ (8*a/r)*(Real.sqrt H/Real.sqrt a) :=
    v13_force_hessian_tested_hs hk ha hr hU hsc hLip x₀ hmode x v
  have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg S) hHS 2
  rw [Real.sq_sqrt hS] at hSq
  change r^4*S ≤ 64*a*r^2*H
  refine (mul_le_mul_of_nonneg_left hSq (pow_nonneg hr.le _)).trans_eq ?_
  simp only [mul_pow,div_pow,Real.sq_sqrt hH₀,Real.sq_sqrt ha.le]
  field_simp [hr.ne',ha.ne']
  ring

set_option maxHeartbeats 1000000 in
/-- Install the origin mixed-jet bound on the genuinely constructed ordered
physical gain solution. There is no independent ODE smoothness premise.
The same bound applies to every probability-preserving skew prefix. -/
theorem v13_actual_ordered_origin_tested_square {U : V ι→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let Γ := (stdGaussian (V ι)).prod (stdGaussian (V ι))
    ∃ e b : ℝ, 0 < e ∧ s < b ∧
      ∃ A : ℝ→ℝ→V ι→V ι→V ι,
        (∀ θ x w, A 0 θ x w = w) ∧
        (∀ t ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → ∀ x w,
          HasDerivAt (fun v => A v θ x w)
            (-r • f (r*Real.sqrt (1-t^2-θ^2)) (x+(r*t) • A t θ x w)) t) ∧
        ∀ (Ψ : (V ι×V ι)→(V ι×V ι)), MeasurePreserving Ψ Γ Γ →
        ∀ x w : V ι,
          let M := fun (p : V ι×V ι) => derivWithin
            (fun t => deriv (orderedForce A f r x (Ψ p).1 (Ψ p).2 t) 0) (Icc 0 s) 0
          (∫ p, (inner ℝ w (M p))^2 ∂Γ) ≤ (64*a*r^2)*observationHessian F r x w := by
  intro F f Γ
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set (V ι))) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hK (q : ℝ) (hq : 0 < q) (hqr : q ≤ r) : LipschitzWith K (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  obtain ⟨e,b,hE,hb,A,hA,hA₀,he,_,hO⟩ := smooth_even_angle_flow hr hs hs1 f hf K hK
  refine ⟨e,b,hE,hb,A,hA₀,hO,fun Ψ hΨ x w => ?_⟩
  exact v13_mixed_gain_origin_tested_square hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hb
    A hA hA₀ he Ψ hΨ x w

end
end ColdStartV13.GainMixedGainL2
