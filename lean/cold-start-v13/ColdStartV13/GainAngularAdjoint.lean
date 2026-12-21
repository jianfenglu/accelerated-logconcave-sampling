import ColdStartV13.GainMixedForwardClock
import ColdStartV13.GainSkew

/-! The angular parameter jet at zero is the exact Gaussian adjoint in
the second independent row, as in Appendix A (reg:jets). -/

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal InnerProduct
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead
open ColdStartV13.GainActualForwardClock ColdStartV13.GainMixedForwardClock
open ColdStartV13.GainSkew ColdStartV13.GainSkewScalar
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing

open private slice_right_compact from ColdStartV13.GainSkew

namespace ColdStartV13.GainAngularAdjoint

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : NormedAddCommGroup ((E×E)→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×E)→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace

/-- For a coefficient that depends only on the first row, the second
Gaussian gradient adjoint acts by multiplication by that Gaussian row.
The test support discharges all weighted integrability. -/
theorem independent_row_adjoint (T : E→E→L[ℝ]E) (hT : Continuous T)
    (ψ : E×E→ℝ) (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) (v : E) :
    (∫ p, ψ p * inner ℝ (T p.1 p.2) v ∂((stdGaussian E).prod (stdGaussian E))) =
      ∫ p, fderiv ℝ ψ p (0,ContinuousLinearMap.adjoint (T p.1) v) ∂((stdGaussian E).prod (stdGaussian E)) := by
  let ν := stdGaussian E
  let A := fun p : E×E => ψ p * inner ℝ (T p.1 p.2) v
  let B := fun p : E×E => fderiv ℝ ψ p (0,ContinuousLinearMap.adjoint (T p.1) v)
  have hA : Integrable A (ν.prod ν) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hψ.continuous.mul (((hT.comp continuous_fst).clm_apply continuous_snd).inner continuous_const)
    · exact hψs.mul_right
  have hB : Integrable B (ν.prod ν) := by
    have hC : Continuous (fun p : E×E => ContinuousLinearMap.adjoint (T p.1) v) :=
      ((ContinuousLinearMap.adjoint.continuous.comp (hT.comp continuous_fst)).clm_apply continuous_const)
    exact (((contDiff_one_iff_fderiv.mp hψ).2).clm_apply
      (continuous_const.prodMk hC)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hψs.fderiv ℝ) (fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp]))
  have hf (w : E) : (∫ g, A (w,g) ∂ν) = ∫ g, B (w,g) ∂ν := by
    let f := fun g : E => ψ (w,g)
    have hfC : ContDiff ℝ 1 f := hψ.comp (contDiff_const.prodMk contDiff_id)
    have hfs : HasCompactSupport f := slice_right_compact hψs w
    have hfD (g : E) :
        fderiv ℝ f g = (fderiv ℝ ψ (w,g)).comp (ContinuousLinearMap.inr ℝ E E) := by
      have hd := ((hψ.differentiable one_ne_zero (w,g)).hasFDerivAt).comp g
        (hasFDerivAt_prodMk_right (𝕜:=ℝ) w g)
      exact hd.fderiv
    have h := gaussian_stein_compact f hfC hfs (ContinuousLinearMap.adjoint (T w) v)
    simp_rw [hfD,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.adjoint_inner_right] at h
    simpa only [A,B,f,mul_comm] using h.symm
  change (∫ p, A p ∂(ν.prod ν)) = ∫ p, B p ∂(ν.prod ν)
  rw [integral_prod _ hA,integral_prod _ hB]
  exact integral_congr_ae (ae_of_all _ hf)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rescaled_center_block {r : ℝ} (hr : 0 < r) (P : E×E→E) (x w : E)
    (hP : DifferentiableAt ℝ P (x,w)) :
    fderiv ℝ (fun y => P (r • y,w)) (r⁻¹ • x) =
      r • fderiv ℝ (fun y => P (y,w)) x := by
  have he : r • (r⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hG : DifferentiableAt ℝ (fun y => P (y,w)) x :=
    hP.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x w).differentiableAt
  have h := hG.hasFDerivAt
  have h' : HasFDerivAt (fun y => P (y,w)) (fderiv ℝ (fun y => P (y,w)) x)
      (r • (r⁻¹ • x)) := by rwa [he]
  have hL : HasFDerivAt (fun y : E => r • y) (r • ContinuousLinearMap.id ℝ E) (r⁻¹ • x) :=
    (hasFDerivAt_id _).const_smul r
  have h'' := h'.comp (r⁻¹ • x) hL
  calc
    _ = (fderiv ℝ (fun y => P (y,w)) x).comp (r • ContinuousLinearMap.id ℝ E) := h''.fderiv
    _ = _ := by ext v; simp

set_option maxHeartbeats 800000 in
/-- The true ordered angular derivative at zero is the adjoint
`δ_G(D_{x/r} Q_t)` in the weak Gaussian sense. The first Gaussian
row and the external center are untouched by this adjoint. -/
theorem ordered_angular_reg_jets_zero {U : E→ℝ} {κ a r s b : ℝ}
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
    (x : E) {t : ℝ} (ht : t ∈ Icc 0 s)
    (ψ : E×E→ℝ) (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) (v : E) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let B := fun w => fderiv ℝ (fun y => f (r*Real.sqrt (1-t^2)) ((r • y)+(r*t) • A t 0 (r • y) w))
      (r⁻¹ • x)
    let Γ := (stdGaussian E).prod (stdGaussian E)
    (∫ p, ψ p * inner ℝ (deriv (orderedForce A f r x p.1 p.2 t) 0) v ∂Γ) =
      ∫ p, fderiv ℝ ψ p (0,ContinuousLinearMap.adjoint (B p.1) v) ∂Γ := by
  intro F f B Γ
  have hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  let q := r*Real.sqrt (1-t^2)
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
  have hAA : ContDiff ℝ 2 (fun p : E×E => A t 0 p.1 p.2) :=
    v13_axis_path_spatialC2 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
      (fun t x w => A t 0 x w) (hA₀ 0) hAxis t ht
  let P := fun p : E×E => f q (p.1+(r*t) • A t 0 p.1 p.2)
  have hP : ContDiff ℝ 1 P := hfc.comp
    (contDiff_fst.add (contDiff_const.smul (hAA.of_le (by norm_num))))
  have hE (w : E) : B w = r • fderiv ℝ (fun y => P (y,w)) x :=
    rescaled_center_block hr P x w (hP.differentiable one_ne_zero (x,w))
  have hBc : Continuous B := by
    have hEq (w : E) : B w = r • (fderiv ℝ P (x,w)).comp (ContinuousLinearMap.inl ℝ E E) := by
      rw [hE,center_partial_is_block P x w (hP.differentiable one_ne_zero (x,w))]
    rw [show B = fun w => r • (fderiv ℝ P (x,w)).comp (ContinuousLinearMap.inl ℝ E E) from funext hEq]
    have hc : Continuous (fun w : E => (x,w)) := continuous_const.prodMk continuous_id
    have hD : Continuous (fun w : E => fderiv ℝ P (x,w)) :=
      (contDiff_one_iff_fderiv.mp hP).2.comp hc
    have hR : Continuous (fun _ : E => ContinuousLinearMap.inl ℝ E E) := continuous_const
    exact (continuous_const (y:=r)).smul (hD.clm_comp hR)
  have hJet (p : E×E) : deriv (orderedForce A f r x p.1 p.2 t) 0 = B p.1 p.2 := by
    rw [(ordered_force_hasDerivAt A f hr hs hs1 hb hf hAC hA₀ hAe ht x p.1 p.2).deriv,hE]
    rfl
  simp_rw [hJet]
  exact independent_row_adjoint B hBc ψ hψ hψs v

end
end ColdStartV13.GainAngularAdjoint
