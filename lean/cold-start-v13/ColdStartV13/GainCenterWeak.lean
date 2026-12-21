import ColdStartV13.GainCenterFamily
import ColdStartV13.GainCenterLaw

/-! The two exact ways to differentiate a compact observation test agree:
through the center-dependent Gaussian transport, and through the tilted
observation density. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainCenterField ColdStartV13.GainFieldLipschitz
open ColdStartV13.GainCenterFamily ColdStartV13.GainCenterLaw
open ColdStartV13.ForceMixing ColdStartV13.ForceContinuity ColdStartV13.CurvatureBridge
open scoped NNReal Topology

namespace ColdStartV13.GainCenterWeak

noncomputable section

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace

section Generic

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

private local instance : NormedAddCommGroup (X→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (X→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((X×Z)→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((X×Z)→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace

/-- Uniform derivative domination for a bounded, jointly C¹ Lipschitz
test, integrating in its second argument. -/
theorem integrate_slice_derivative (μ : Measure Z) [IsFiniteMeasure μ]
    (f : X×Z→ℝ) (hf : ContDiff ℝ 1 f) {K : ℝ≥0} (hK : LipschitzWith K f)
    (B : ℝ) (hB : ∀ p, ‖f p‖ ≤ B) (x : X) :
    HasFDerivAt (fun y => ∫ z, f (y,z) ∂μ)
      (∫ z, fderiv ℝ (fun y => f (y,z)) x ∂μ) x ∧
    Integrable (fun z => fderiv ℝ (fun y => f (y,z)) x) μ := by
  let I := ContinuousLinearMap.inl ℝ X Z
  let F := fun y z => f (y,z)
  let D := fun y z => (fderiv ℝ f (y,z)).comp I
  have hD (y : X) (z : Z) : HasFDerivAt (F · z) (D y z) y := by
    let j := fun u : X => (u,z)
    have hj : HasFDerivAt j I y := hasFDerivAt_prodMk_left y z
    have hF : HasFDerivAt f (fderiv ℝ f (y,z)) (j y) :=
      (hf.differentiable (by norm_num) _).hasFDerivAt
    exact hF.comp y hj
  have hEq (y : X) : (fun z => fderiv ℝ (fun u => f (u,z)) y) = D y :=
    funext fun z => (hD y z).fderiv
  have hbound (y : X) (z : Z) : ‖D y z‖ ≤ (K:ℝ)*‖I‖ :=
    ((fderiv ℝ f (y,z)).opNorm_comp_le I).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _))
  have hTm (y : X) : AEStronglyMeasurable (F y) μ :=
    (hf.continuous.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.aestronglyMeasurable
  have hDc : Continuous (fderiv ℝ f) := (contDiff_one_iff_fderiv.mp hf).2
  have hDm : AEStronglyMeasurable (D x) μ :=
    ((hDc.comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const : Continuous (D x)).stronglyMeasurable.aestronglyMeasurable
  have hi : Integrable (F x) μ :=
    Integrable.of_bound (hTm x) B (Filter.Eventually.of_forall (fun z => hB (x,z)))
  have hDi : Integrable (D x) μ :=
    Integrable.of_bound hDm ((K:ℝ)*‖I‖) (Filter.Eventually.of_forall (fun z => hbound x z))
  rw [hEq x]
  refine ⟨?_,hDi⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=μ) (F:=F) (F':=D)
    (bound:=fun _ => (K:ℝ)*‖I‖) univ_mem (Filter.Eventually.of_forall hTm) hi hDm
    (Filter.Eventually.of_forall (fun z y _ => hbound y z)) (integrable_const _)
    (Filter.Eventually.of_forall (fun z y _ => hD y z))

end Generic

section Actual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : NormedAddCommGroup ((E×E)→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×E)→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 800000 in
/-- Compact weak identity for the genuine external-center derivative of
the same Gaussian gain transport that realizes the tilted law. -/
theorem v13_gain_weak_center_pairing {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (G : ℝ→Gain) (hG : ContDiff ℝ 1 G)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hg : ∀ t ∈ Icc t₀ t₁, G t ∈ disk) (hzero : G t₀ = 0) :
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    ∃ Y : State E → ℝ → E×E,
      (∀ p, Y p t₀ = p.2 ∧ ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (Y p)
        (actualVelocity μ F r p.1 G t (Y p t)) (Icc t₀ t₁) t) ∧
      (∀ t ∈ Icc t₀ t₁, ContDiff ℝ 1 (fun p => Y p t)) ∧
      (∀ x t, t ∈ Icc t₀ t₁ →
        Measure.map (fun z => Y (x,z) t) Γ = (pairObservationJoint μ x r (G t).1 (G t).2).fst) ∧
      ∀ t ∈ Icc t₀ t₁, ∀ x h : E, ∀ φ : E×E→ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        (∫ z, fderiv ℝ (fun y => φ (Y (y,z) t)) x h ∂Γ) =
        ∫ z, φ z * inner ℝ (meanForce μ F r x -
          pairForce μ F r x (G t) z) h ∂(pairObservationJoint μ x r (G t).1 (G t).2).fst := by
  intro F μ Γ
  obtain ⟨M,Y,hY,hYC,hPush⟩ := v13_gain_from_zero_center_family hk ha hr hr1 hU hsc hLip
    x₀ hmode G hG ht hg hzero
  refine ⟨Y,hY,fun t ht' => (hYC t ht').1,hPush,fun t ht' x h φ hφ hφs => ?_⟩
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hFF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hFL : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  obtain ⟨C,hC⟩ := (contDiff_one_iff_fderiv.mp hφ).2.norm.bddAbove_range_of_hasCompactSupport
    (HasCompactSupport.fderiv ℝ hφs).norm
  let K : ℝ≥0 := ⟨max 0 C,le_max_left ..⟩
  have hK : LipschitzWith K φ := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hφ.differentiable (by norm_num))
    intro y
    exact (hC (mem_range_self y)).trans (le_max_right ..)
  obtain ⟨B,hB⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hφs.norm
  let f := φ ∘ fun p : State E => Y p t
  have hf := hφ.comp (hYC t ht').1
  have hLf := hK.comp (hYC t ht').2
  have hBf (p : State E) : ‖f p‖ ≤ B := hB (mem_range_self (Y p t))
  have hder := integrate_slice_derivative Γ f hf hLf B hBf x
  let ν := fun y => (pairObservationJoint μ y r (G t).1 (G t).2).fst
  let S := fun y z => meanForce μ F r y-pairForce μ F r y (G t) z
  have hν := pair_gain_expectation_hasFDerivAt hFF hFL hZ hr (hg t ht') x φ hφ.continuous hφs
  have hν' : HasFDerivAt (fun y => ∫ z, φ z ∂ν y)
      (∫ z, φ z • (toDual ℝ E) (S x z) ∂ν x) x := by
    simpa only [ν,S,pairForce,radius_eq_scale] using hν
  have hEq (y : E) : (∫ z, φ z ∂ν y) = ∫ z, f (y,z) ∂Γ := by
    change (∫ z, φ z ∂(pairObservationJoint (gibbs (scaledPotential U a)) y r (G t).1 (G t).2).fst) = _
    rw [← hPush y t ht']
    have hYt : Continuous (fun z => Y (y,z) t) :=
      ((hYC t ht').1.continuous).comp (continuous_const.prodMk continuous_id)
    exact integral_map hYt.measurable.aemeasurable hφ.continuous.stronglyMeasurable.aestronglyMeasurable
  have h' := hder.1.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)
  have hD := h'.unique hν'
  have hI1 := (ContinuousLinearMap.apply ℝ ℝ h).integral_comp_comm hder.2
  have hIν (z : E×E) : ContinuousAt (S x) z := by
    let j : E×E → Gain×(E×E) := fun w => (G t,w)
    have hj : ContinuousAt j z := (continuous_const.prodMk continuous_id).continuousAt
    have hq : ContinuousAt (fun w : Gain×(E×E) => pairForce μ F r x w.1 w.2) (j z) :=
      pairForce_continuousAt μ hFL hr x (G t,z) (hg t ht')
    exact continuousAt_const.sub (hq.comp hj)
  have hνprob : IsProbabilityMeasure (ν x) := by
    have : IsProbabilityMeasure (pairObservationJoint μ x r (G t).1 (G t).2) :=
      pairObservation_probability μ x hr (G t).1 (G t).2
    infer_instance
  let : IsProbabilityMeasure (ν x) := hνprob
  have hCS : Continuous (fun z => φ z • (toDual ℝ E) (S x z)) :=
    hφ.continuous.smul ((toDual ℝ E).continuous.comp (continuous_iff_continuousAt.mpr hIν))
  have hI2 : Integrable (fun z => φ z • (toDual ℝ E) (S x z)) (ν x) :=
    hCS.integrable_of_hasCompactSupport hφs.smul_right
  have hI := (ContinuousLinearMap.apply ℝ ℝ h).integral_comp_comm hI2
  rw [← hD] at hI
  change (∫ z, (φ z • (toDual ℝ E) (S x z)) h ∂ν x) = _ at hI
  simp only [smul_apply,smul_eq_mul,toDual_apply_apply] at hI
  change (∫ z, (fderiv ℝ (fun y => f (y,z)) x) h ∂Γ) =
    ∫ z, φ z * inner ℝ (S x z) h ∂ν x
  exact hI1.trans hI.symm

end Actual
end
end ColdStartV13.GainCenterWeak
