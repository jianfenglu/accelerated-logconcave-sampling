import ColdStartV13.GainFlowDerivative

/-!
# Invertibility of the endpoint spatial derivative
-/

open Filter Set
open scoped NNReal Topology

namespace ColdStartV13.GainFlowInverseDerivative

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The inverse Lipschitz constant gives a derivative lower bound for any
differentiable bi-Lipschitz equivalence. -/
theorem derivative_lower_of_lipschitz_symm (Φ : W ≃ W) {M : ℝ≥0}
    (hI : LipschitzWith M Φ.symm) {J : W →L[ℝ] W} {x : W}
    (hJ : HasFDerivAt Φ J x) (w : W) :
    ‖w‖ ≤ (M:ℝ)*‖J w‖ := by
  let q := fun s : ℝ => Φ (x+s • w)
  have hlin : HasDerivAt (fun s : ℝ => x+s • w) w 0 := by
    simpa only [id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
  have hq : HasDerivAt q (J w) 0 := by
    have h : x+(0:ℝ) • w = x := by simp
    exact (h ▸ hJ).comp_hasDerivAt 0 hlin
  have hlim : Tendsto (fun s : ℝ => (M:ℝ)*‖slope q 0 s‖) (𝓝[≠] 0) (𝓝 ((M:ℝ)*‖J w‖)) :=
    tendsto_const_nhds.mul hq.tendsto_slope.norm
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=({0}ᶜ : Set ℝ))] with s hs
  have hs' : s ≠ 0 := hs
  have hnorm : 0 < ‖s‖ := norm_pos_iff.mpr hs'
  have h := hI.norm_sub_le (Φ (x+s • w)) (Φ x)
  simp only [Equiv.symm_apply_apply, add_sub_cancel_left,norm_smul] at h
  have h0 : q 0 = Φ x := by simp [q]
  rw [slope_def_module,sub_zero,h0,norm_smul,norm_inv]
  calc
    ‖w‖ ≤ (M:ℝ)*‖Φ (x+s • w)-Φ x‖/‖s‖ :=
      (le_div_iff₀ hnorm).mpr (by rwa [mul_comm ‖w‖])
    _ = (M:ℝ)*(‖s‖⁻¹*‖q s-Φ x‖) := by dsimp [q]; ring

/-- In finite dimensions, the derivative of a differentiable bi-Lipschitz
equivalence is itself an invertible continuous linear map. -/
theorem derivative_bijective_of_lipschitz_symm [FiniteDimensional ℝ W] (Φ : W ≃ W)
    {M : ℝ≥0} (hI : LipschitzWith M Φ.symm) {J : W →L[ℝ] W} {x : W}
    (hJ : HasFDerivAt Φ J x) : Function.Bijective J := by
  have h₁ : Function.Injective J := by
    intro u w huw
    have h := derivative_lower_of_lipschitz_symm Φ hI hJ (u-w)
    rw [map_sub,huw,sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at h
    exact h
  exact ⟨h₁, (LinearMap.injective_iff_surjective (f:=J.toLinearMap)).mp h₁⟩

section Actual

open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainGlobal
open ColdStartV13.GainFieldLipschitz ColdStartV13.GaussianConvolution
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge
open ColdStartV13.PosteriorHessianContinuity ColdStartV13.GainFlowDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private noncomputable local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace

/-- Actual compact-time gain flow with invertible endpoint variational
Jacobian. This supplies the inverse spatial operator that appears in
Eq. (variation), but not its derivative or the center variation. -/
theorem v13_gain_flow_invertible_derivative {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (x : E)
    (G : ℝ → Gain) (hG : ContDiff ℝ 1 G) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hgain : ∀ t ∈ Icc t₀ t₁, G t ∈ disk) :
    let F := scaledPotential U a
    let μ := gibbs F
    let v := actualVelocity μ F r x G
    let D := fun t z => fieldJacobian μ x r (G t) (deriv G t) z
    ∃ M : ℝ≥0, ∃ Φ : (E×E) ≃ (E×E), ∃ α : (E×E) → ℝ → (E×E),
      LipschitzWith M Φ ∧ LipschitzWith M Φ.symm ∧
      (∀ y, α y t₀ = y ∧ α y t₁ = Φ y ∧
        ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (α y) (v t (α y t)) (Icc t₀ t₁) t) ∧
      ∀ y, ∃ J : ℝ → (E×E) →L[ℝ] (E×E),
        J t₀ = ContinuousLinearMap.id ℝ (E×E) ∧
        (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt J ((D t (α y t)).comp (J t)) (Icc t₀ t₁) t) ∧
        HasFDerivAt Φ (J t₁) y ∧ Function.Bijective (J t₁) := by
  intro F μ v D
  obtain ⟨M,Φ,α,hΦ,hΦi,hα,hJ⟩ :=
    v13_gain_flow_hasFDerivAt hk ha hr hr1 hU hsc hLip x₀ hmode x G hG ht hgain
  refine ⟨M,Φ,α,hΦ,hΦi,hα,fun y => ?_⟩
  obtain ⟨J,hJ₀,hJ',hDeriv⟩ := hJ y
  exact ⟨J,hJ₀,hJ',hDeriv,derivative_bijective_of_lipschitz_symm Φ hΦi hDeriv⟩

end Actual

end ColdStartV13.GainFlowInverseDerivative
