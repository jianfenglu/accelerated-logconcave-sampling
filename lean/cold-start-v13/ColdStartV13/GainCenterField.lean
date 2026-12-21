import ColdStartV13.GainFlowJoint
import ColdStartV13.GainFlowInverseDerivative

/-!
# The actual gain field with external center as a frozen state coordinate

The affine posterior center is now a continuous linear map of the
external center and the observed rows together. Its derivative is the
actual smoothed Hessian, not an auxiliary regularity hypothesis.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainFieldLipschitz
open ColdStartV13.ObservationDerivatives ColdStartV13.ForceMixing ColdStartV13.ForceContinuity
open ColdStartV13.PosteriorHessianContinuity ColdStartV13.CurvatureBridge
open scoped NNReal Topology

-- Narrow, named reuse of the already checked internal curvature-to-Lipschitz
-- adapter. No private-name spelling or edit to the imported module is needed.
open private ColdStartV13.GainFieldLipschitz.gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz
open private ColdStartV13.PosteriorHessianContinuity.continuous_centerLinear
  ColdStartV13.PosteriorHessianContinuity.continuous_velocityLinear
  from ColdStartV13.PosteriorHessianContinuity

namespace ColdStartV13.GainCenterField

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

abbrev State (E : Type*) := E × (E×E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
def liftedCenter (r : ℝ) (g : Gain) : State E →L[ℝ] E :=
  ContinuousLinearMap.fst ℝ E (E×E) +
    (centerLinear (E:=E) r g).comp (ContinuousLinearMap.snd ℝ E (E×E))

def liftedVelocity (μ : Measure E) (F : E → ℝ) (r : ℝ) (G : ℝ → Gain)
    (t : ℝ) (p : State E) : State E :=
  (0,actualVelocity μ F r p.1 G t p.2)

def centerJacobian (μ : Measure E) (r : ℝ) (g v : Gain) (p : State E) :
    E →L[ℝ] (E×E) :=
  let H := fderiv ℝ (fderiv ℝ (smoothedPotential μ (r*radius g))) (liftedCenter r g p)
  (velocityLinear (E:=E) r v).comp ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp H)

def liftedJacobian (μ : Measure E) (r : ℝ) (g v : Gain) (p : State E) :
    State E →L[ℝ] State E :=
  (ContinuousLinearMap.inr ℝ E (E×E)).comp
    ((centerJacobian μ r g v p).comp (liftedCenter r g))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem liftedCenter_apply (r : ℝ) (g : Gain) (p : State E) :
    liftedCenter r g p = p.1 + r • (g.1 • p.2.1 + g.2 • p.2.2) := by
  simp [liftedCenter,centerLinear,smul_add,smul_smul]

omit [BorelSpace E] in
theorem liftedVelocity_eq (μ : Measure E) (F : E → ℝ) (r : ℝ) (G : ℝ → Gain) (t : ℝ) :
    liftedVelocity μ F r G t =
      (ContinuousLinearMap.inr ℝ E (E×E)) ∘
        (velocityLinear (E:=E) r (deriv G t)) ∘
        (meanForce μ F (r*radius (G t))) ∘ (liftedCenter r (G t)) := by
  funext p
  simp only [Function.comp_apply,liftedCenter_apply]
  simp [liftedVelocity,actualVelocity,pairForce,velocityLinear,smul_smul,mul_comm]

theorem liftedVelocity_hasFDerivAt {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (G : ℝ → Gain) (t : ℝ) (hg : G t ∈ disk) (p : State E) :
    HasFDerivAt (liftedVelocity (gibbs F) F r G t)
      (liftedJacobian (gibbs F) r (G t) (deriv G t) p) p := by
  let A := liftedCenter (E:=E) r (G t)
  let D := velocityLinear (E:=E) r (deriv G t)
  let I := ContinuousLinearMap.inr ℝ E (E×E)
  have hs : 0 < r*radius (G t) := mul_pos hr (Real.sqrt_pos.mpr (sub_pos.mpr hg))
  have h := meanForce_hasFDerivAt hF hL hZ hs (A p)
  rw [liftedVelocity_eq]
  exact I.hasFDerivAt.comp p (D.hasFDerivAt.comp p (h.comp p A.hasFDerivAt))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_liftedCenter (r : ℝ) : Continuous (liftedCenter (E:=E) r) :=
  continuous_const.add ((ColdStartV13.PosteriorHessianContinuity.continuous_centerLinear r).clm_comp continuous_const)

theorem liftedVelocity_continuousAt (μ : Measure E) [IsProbabilityMeasure μ]
    {F : E→ℝ} {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    {r : ℝ} (hr : 0 < r) (G : ℝ→Gain) (hG : ContDiff ℝ 1 G)
    (p : ℝ×State E) (hg : G p.1 ∈ disk) :
    ContinuousAt (fun q : ℝ×State E => liftedVelocity μ F r G q.1 q.2) p := by
  let A := fun q : ℝ×State E => liftedCenter (E:=E) r (G q.1)
  let D := fun q : ℝ×State E => velocityLinear (E:=E) r (deriv G q.1)
  let C := fun q : ℝ×State E => (r*radius (G q.1),A q q.2)
  have hDg : Continuous (deriv G) := by
    have h := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using h.clm_apply (continuous_const (y:=(1:ℝ)))
  have hA : Continuous A := (continuous_liftedCenter r).comp (hG.continuous.comp continuous_fst)
  have hD : Continuous D := (ColdStartV13.PosteriorHessianContinuity.continuous_velocityLinear r).comp (hDg.comp continuous_fst)
  have hC₁ : Continuous (fun q : ℝ×State E => r*radius (G q.1)) := by
    have hR : Continuous radius := by unfold radius; fun_prop
    exact continuous_const.mul (hR.comp (hG.continuous.comp continuous_fst))
  have hC : Continuous C := hC₁.prodMk (hA.clm_apply continuous_snd)
  have hs : 0 < (C p).1 := mul_pos hr (Real.sqrt_pos.mpr (sub_pos.mpr hg))
  have hV := hD.continuousAt.clm_apply
    ((meanForce_continuousAt_radius_center μ hL (C p) hs).comp hC.continuousAt)
  have hW := (ContinuousLinearMap.inr ℝ E (E×E)).continuous.continuousAt.comp hV
  convert hW using 1
  funext q
  rw [liftedVelocity_eq]
  rfl

theorem liftedJacobian_continuousAt (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (G : ℝ→Gain) (hG : ContDiff ℝ 1 G)
    (p : ℝ×State E) (hg : G p.1 ∈ disk) :
    ContinuousAt (fun q : ℝ×State E => liftedJacobian μ r (G q.1) (deriv G q.1) q.2) p := by
  let A := fun q : ℝ×State E => liftedCenter (E:=E) r (G q.1)
  let D := fun q : ℝ×State E => velocityLinear (E:=E) r (deriv G q.1)
  let C := fun q : ℝ×State E => (r*radius (G q.1),A q q.2)
  have hDg : Continuous (deriv G) := by
    have h := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using h.clm_apply (continuous_const (y:=(1:ℝ)))
  have hA : Continuous A := (continuous_liftedCenter r).comp (hG.continuous.comp continuous_fst)
  have hD : Continuous D := (ColdStartV13.PosteriorHessianContinuity.continuous_velocityLinear r).comp (hDg.comp continuous_fst)
  have hC₁ : Continuous (fun q : ℝ×State E => r*radius (G q.1)) := by
    have hR : Continuous radius := by unfold radius; fun_prop
    exact continuous_const.mul (hR.comp (hG.continuous.comp continuous_fst))
  have hC : Continuous C := hC₁.prodMk (hA.clm_apply continuous_snd)
  have hs : 0 < (C p).1 := mul_pos hr (Real.sqrt_pos.mpr (sub_pos.mpr hg))
  have hh := (smoothed_hessian_continuousAt μ (C p) hs).comp hC.continuousAt
  let I := ContinuousLinearMap.inr ℝ E (E×E)
  let R := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hR := (show ContinuousAt (fun _ : ℝ×State E => R) p from continuousAt_const).clm_comp hh
  have hDR := hD.continuousAt.clm_comp hR
  have hA' := hDR.clm_comp hA.continuousAt
  exact (show ContinuousAt (fun _ : ℝ×State E => I) p from continuousAt_const).clm_comp hA'

/-- Frozen-center block field is globally Lipschitz once the actual
smoothed Hessian bound is supplied by the normalized input theorem. -/
theorem v13_lifted_lipschitz {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (G : ℝ→Gain) (t : ℝ) (hg : G t ∈ disk) :
    let F := scaledPotential U a
    let μ := gibbs F
    let I := ContinuousLinearMap.inr ℝ E (E×E)
    let D := velocityLinear (E:=E) r (deriv G t)
    let A := liftedCenter (E:=E) r (G t)
    LipschitzWith (‖I‖₊ * (‖D‖₊ * (⟨a,ha.le⟩ * ‖A‖₊)))
      (liftedVelocity μ F r G t) := by
  intro F μ I D A
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hd := hU.differentiable (by norm_num)
  have hFF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  have hL : LipschitzWith (⟨a,ha.le⟩:ℝ≥0) (gradient F) :=
    lipschitz_scaled_gradient hd hLip ⟨a,ha.le⟩
  have hs : 0 < r*radius (G t) := mul_pos hr (Real.sqrt_pos.mpr (sub_pos.mpr hg))
  have hrad₁ : radius (G t) ≤ 1 := by
    simpa [radius] using Real.sqrt_le_sqrt
      (show 1 - ((G t).1^2+(G t).2^2) ≤ (1:ℝ) by nlinarith [sq_nonneg (G t).1,sq_nonneg (G t).2])
  have hcurv := ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature hk ha hs
    ((mul_le_mul_of_nonneg_left hrad₁ hr.le).trans (by simpa using hr1)) hsc hd hLip x₀ hmode
  let : IsProbabilityMeasure μ := hcurv.1
  have hG := ColdStartV13.GainFieldLipschitz.gradient_lipschitz_of_bounds (smoothedPotential_contDiff μ hs)
    (show 0 ≤ a/(κ+a) by positivity) ha.le hcurv.2.1
  have hQ : meanForce μ F (r*radius (G t)) = gradient (smoothedPotential μ (r*radius (G t))) := by
    funext y
    exact meanForce_eq_gradient_smoothed hFF hL hZ hs y
  rw [liftedVelocity_eq,hQ]
  exact I.lipschitzWith.comp (D.lipschitzWith.comp (hG.comp A.lipschitzWith))

/-- One compact-time block ODE supplies the genuine joint spatial variation
in the external center and in the initial observation. -/
theorem v13_lifted_flow_variation {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (G : ℝ→Gain) (hG : ContDiff ℝ 1 G)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hg : ∀ t ∈ Icc t₀ t₁, G t ∈ disk) :
    let F := scaledPotential U a
    let μ := gibbs F
    let v := liftedVelocity μ F r G
    let D := fun t p => liftedJacobian μ r (G t) (deriv G t) p
    ∃ P : State E → ℝ → State E, ∃ J : State E → ℝ → State E →L[ℝ] State E,
      (∀ q, P q t₀ = q ∧
        ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (P q) (v t (P q t)) (Icc t₀ t₁) t) ∧
      (∀ q, J q t₀ = ContinuousLinearMap.id ℝ (State E)) ∧
      (∀ q t, t ∈ Icc t₀ t₁ →
        HasDerivWithinAt (J q) ((D t (P q t)).comp (J q t)) (Icc t₀ t₁) t) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ q, HasFDerivAt (fun p => P p t) (J q t) q) := by
  intro F μ v D
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hFF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hFL : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  have hvc : ContinuousOn (Function.uncurry v) (Icc t₀ t₁ ×ˢ Set.univ) :=
    fun q hq => (liftedVelocity_continuousAt μ hFL hr G hG q (hg q.1 hq.1)).continuousWithinAt
  have hCt (q : State E) : ContinuousOn (fun t => v t q) (Icc t₀ t₁) :=
    hvc.comp (continuous_id.continuousOn.prodMk continuousOn_const) (fun _ h => ⟨h,trivial⟩)
  let k := fun t => ‖ContinuousLinearMap.inr ℝ E (E×E)‖₊ *
    (‖velocityLinear (E:=E) r (deriv G t)‖₊ * (a₀ * ‖liftedCenter (E:=E) r (G t)‖₊))
  have hDg : Continuous (deriv G) := by
    have h := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using h.clm_apply (continuous_const (y:=(1:ℝ)))
  have hkC : Continuous k :=
    continuous_const.mul (((ColdStartV13.PosteriorHessianContinuity.continuous_velocityLinear r).comp
      hDg).nnnorm.mul (continuous_const.mul
        (((continuous_liftedCenter r).comp hG.continuous).nnnorm)))
  have hne : (Icc t₀ t₁).Nonempty := ⟨t₀,left_mem_Icc.mpr ht.le⟩
  obtain ⟨tk,_,hK⟩ := isCompact_Icc.exists_isMaxOn hne hkC.continuousOn
  obtain ⟨tb,_,hB⟩ := isCompact_Icc.exists_isMaxOn hne (hCt 0).nnnorm
  let K : ℝ≥0 := k tk
  have hL (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : LipschitzWith K (v t) :=
    (v13_lifted_lipschitz hk ha hr hr1 hU hsc hLip x₀ hmode G t (hg t ht')).weaken (hK ht')
  have hB' (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : ‖v t 0‖ ≤ ‖v tb 0‖₊ := by exact_mod_cast hB ht'
  choose P hP₀ hP using ColdStartV13.GainGlobal.ode_on_compact_right v ht K ‖v tb 0‖₊ hL hCt hB'
  have hD (t : ℝ) (ht' : t ∈ Icc t₀ t₁) (q : State E) : HasFDerivAt (v t) (D t q) q :=
    liftedVelocity_hasFDerivAt hFF hFL hZ hr G t (hg t ht') q
  have hDc (t : ℝ) (ht' : t ∈ Icc t₀ t₁) (q : State E) :
      ContinuousAt (fun p : ℝ×State E => D p.1 p.2) (t,q) :=
    liftedJacobian_continuousAt μ hr G hG (t,q) (hg t ht')
  obtain ⟨J,hJ₀,hJ,_,hJD,_⟩ := ColdStartV13.GainFlowJoint.flow_joint_contDiffOn ht v K hL hvc
    (fun p => D p.1 p.2) hD hDc P hP₀ hP
  exact ⟨P,J,fun q => ⟨hP₀ q,hP q⟩,hJ₀,hJ,hJD⟩

end
end ColdStartV13.GainCenterField
