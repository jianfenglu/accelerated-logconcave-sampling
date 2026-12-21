import ColdStartV13.GainFirstBounds
import ColdStartV13.GainActualForwardClock

/-!
# Mixed angular and local-clock derivative

For the exact ordered read the angular impulse slope is
`-Dₓ A_s(x,Wᵤ) Gᵤ`. The next local-clock derivative is therefore a
genuine mixed derivative with one second spatial variation and one
first-variation term. This file separates that exact identity and its
pointwise estimate from any higher quadrature norm bounds.
-/

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainActualForwardClock ColdStartV13.GainFirstBounds
open ColdStartV13.GainForwardClock ColdStartV13.GainSkewScalar ColdStartV13.GainSkewRegularity
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing

namespace ColdStartV13.GainMixedForwardClock

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : NormedAddCommGroup ((E×E)→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×E)→L[ℝ]E) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((E×E)→L[ℝ](E×E)→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedAddCommGroup (E→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]E) := ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem center_partial_is_block (P : E×E→E) (x w : E)
    (hP : DifferentiableAt ℝ P (x,w)) :
    fderiv ℝ (fun y => P (y,w)) x =
      (fderiv ℝ P (x,w)).comp (ContinuousLinearMap.inl ℝ E E) := by
  have hh := hP.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x w)
  exact hh.fderiv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Exact mixed derivative at angle zero, in terms of the two trajectory
velocities. The order is the time derivative of the already constructed
ordinary angular derivative. -/
theorem mixed_clock_angle_derivative
    (P : E×E→E) (hP : ContDiff ℝ 2 P) (x : E) (W G : ℝ→E)
    (D : ℝ→ℝ→E) {u : ℝ} (W' G' : E)
    (hW : HasDerivAt W W' u) (hG : HasDerivAt G G' u)
    (hD : ∀ᶠ v in 𝓝 u, HasDerivAt (D v)
      (-(fderiv ℝ (fun y => P (y,W v)) x) (G v)) 0) :
    HasDerivAt (fun v => deriv (D v) 0)
      (- (fderiv ℝ (fderiv ℝ P) (x,W u) (0,W')) (G u,0) -
        (fderiv ℝ (fun y => P (y,W u)) x) G') u := by
  let J := fun v => fderiv ℝ P (x,W v)
  let C := ContinuousLinearMap.inl ℝ E E
  let L := fderiv ℝ (fderiv ℝ P) (x,W u)
  have hJ : HasDerivAt J (L (0,W')) u := by
    have ht : HasDerivAt (fun v => (x,W v)) (0,W') u :=
      (hasDerivAt_const u x).prodMk hW
    have h₂ := (hP.fderiv_right (m:=1) (by norm_num)).differentiable_one (x,W u)
    exact h₂.hasFDerivAt.comp_hasDerivAt u ht
  have hCG : HasDerivAt (fun v => C (G v)) (C G') u :=
    C.hasFDerivAt.comp_hasDerivAt u hG
  have h := (hJ.clm_apply hCG).neg
  have hEq : (fun v => deriv (D v) 0) =ᶠ[𝓝 u] (fun v => -(J v) (C (G v))) := by
    filter_upwards [hD] with v hDv
    rw [hDv.deriv,center_partial_is_block P x (W v)
      (hP.differentiable (by norm_num) (x,W v))]
    rfl
  refine (h.congr_of_eventuallyEq hEq).congr_deriv ?_
  rw [center_partial_is_block P x (W u) (hP.differentiable (by norm_num) (x,W u))]
  change -((L (0,W')) (G u,0) + (J u) (G',0)) =
    -((L (0,W')) (G u,0)) - (J u) (G',0)
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise mixed estimate, without replacing actual Hessian and
velocity factors by discrete approximation constants. -/
theorem mixed_clock_angle_norm
    (P : E×E→E) (hP : ContDiff ℝ 2 P) (x : E) (W G : ℝ→E)
    (D : ℝ→ℝ→E) {u : ℝ} (W' G' : E)
    (hW : HasDerivAt W W' u) (hG : HasDerivAt G G' u)
    (hD : ∀ᶠ v in 𝓝 u, HasDerivAt (D v)
      (-(fderiv ℝ (fun y => P (y,W v)) x) (G v)) 0) :
    ‖deriv (fun v => deriv (D v) 0) u‖ ≤
      ‖fderiv ℝ (fderiv ℝ P) (x,W u)‖*‖W'‖*‖G u‖ +
      ‖fderiv ℝ (fun y => P (y,W u)) x‖*‖G'‖ := by
  rw [(mixed_clock_angle_derivative P hP x W G D W' G' hW hG hD).deriv]
  let L := fderiv ℝ (fderiv ℝ P) (x,W u)
  let C := fderiv ℝ (fun y => P (y,W u)) x
  calc
    _ ≤ ‖-((L (0,W')) (G u,0))‖ + ‖C G'‖ := norm_sub_le _ _
    _ = ‖(L (0,W')) (G u,0)‖+‖C G'‖ := by rw [norm_neg]
    _ ≤ (‖L‖*‖W'‖)*‖G u‖+‖C‖*‖G'‖ := by
      apply add_le_add _ (C.le_opNorm _)
      refine ((L (0,W')).le_opNorm (G u,0)).trans ?_
      have h : ‖L (0,W')‖ ≤ ‖L‖*‖W'‖ := by
        simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using L.le_opNorm (0,W')
      simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using
        mul_le_mul_of_nonneg_right h (norm_nonneg (G u))

set_option maxHeartbeats 800000 in
/-- The exact scalar endpoints of any constructed physical axis family
have two spatial derivatives, even though the original normalized
target only has a continuous Lipschitz gradient. -/
theorem v13_axis_path_spatialC2 {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (A : ℝ→E→E→E) (hA₀ : ∀ x w, A 0 x w = w)
    (hA : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u x w)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r x t (A t x w))
      (Icc 0 s) t) :
    ∀ t ∈ Icc 0 s, ContDiff ℝ 2 (fun p : E×E => A t p.1 p.2) := by
  let F := scaledPotential U a
  let μ := gibbs F
  let f := meanForce μ F
  let B := fun (p : E×E) (t : ℝ) => A t p.1 p.2
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hK (q : ℝ) (hq : 0 < q) (hqr : q ≤ r) : LipschitzWith K (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  have hB (p : E×E) : B p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (B p)
      (-r • f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • B p t)) (Icc 0 s) t :=
    ⟨hA₀ p.1 p.2,fun t ht => hA t ht p.1 p.2⟩
  obtain ⟨P,hP,hPC,_,_⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  intro t ht
  have he : (fun p => P p t) = fun p => A t p.1 p.2 :=
    funext (fun p => axis_paths_agree P B f hr hs hs1 K hK hP hB p t ht)
  rw [← he]
  exact hPC t ht

set_option maxHeartbeats 800000 in
/-- Apply the mixed estimate to the actual physical clock and the exact
forward-clock angular impulse. The C² endpoint and sharp first derivative
bound follow from the original C¹ normalized potential. -/
theorem v13_mixed_forward_clock_norm {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (A : ℝ→E→E→E) (hA₀ : ∀ x w, A 0 x w = w)
    (hA : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u x w)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r x t (A t x w))
      (Icc 0 s) t)
    (x : E) {δ : ℝ} (hδ : 0 ≤ δ) (W G : ℝ→E) (D : ℝ→ℝ→E)
    (M : E→E→L[ℝ]E) (S : E→E) (u : ℝ)
    (hW : HasDerivAt W (δ • M (W u) (G u)) u)
    (hG : HasDerivAt G (δ • S (W u)) u)
    (hD : ∀ᶠ v in 𝓝 u, HasDerivAt (D v)
      (-(fderiv ℝ (fun y => A s y (W v)) x) (G v)) 0) :
    let P := fun p : E×E => A s p.1 p.2
    ‖deriv (fun v => deriv (D v) 0) u‖ ≤
      δ*(‖fderiv ℝ (fderiv ℝ P) (x,W u)‖*‖M (W u)‖*‖G u‖^2 +
        (r*a*s)*‖S (W u)‖) := by
  intro P
  have hPs : ContDiff ℝ 2 P :=
    v13_axis_path_spatialC2 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA₀ hA
      s (right_mem_Icc.mpr hs.le)
  have hL := mixed_clock_angle_norm P hPs x W G D _ _ hW hG hD
  have hCx := v13_center_read_norm_bound hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA₀ hA
    s (right_mem_Icc.mpr hs.le) x (W u)
  simp only [norm_smul,Real.norm_of_nonneg hδ] at hL
  exact hL.trans (calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ P) (x,W u)‖*(δ*(‖M (W u)‖*‖G u‖))*‖G u‖ +
        (r*a*s)*(δ*‖S (W u)‖) := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((M (W u)).le_opNorm _) hδ) (norm_nonneg _)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hCx (by positivity))
    _ = _ := by ring)

end
end ColdStartV13.GainMixedForwardClock
