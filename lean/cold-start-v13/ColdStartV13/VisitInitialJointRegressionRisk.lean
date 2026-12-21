import ColdStartV13.VisitInitialRawMarkDerivative
import ColdStartV13.VisitInitialConditionalRegressionIdentity
import ColdStartV13.VisitInitialGaussianRegression

namespace ColdStartV13.VisitInitialJointRegressionRisk
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap WithLp Filter
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualPhaseMomentumL2 ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.VisitInitialRawMarkDerivative ColdStartV13.VisitInitialSignedNeumann
open ColdStartV13.VisitInitialConditionalRegressionIdentity ColdStartV13.VisitInitialGaussianRegression
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.GaussianConvolution ColdStartV13.HeatEntropyDrop ColdStartV13.RetainedWarmLikelihood
open private gain_data from ColdStartV13.VisitFullMomentumHeatScore
open scoped ENNReal ProbabilityTheory RealInnerProductSpace BigOperators
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "E" => X×X
local notation "G" => stdGaussian X

def jointDiag (k : Joint X→ℝ) (p : ℝ) (v : X) (z : E) : ℝ :=
  (⟪qJoint k p z v,v⟫_ℝ+(1+p)*‖v‖^2)/(1+p)^2

theorem qJoint_continuous (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (p : ℝ) : Continuous (qJoint k p) := by
  let K := (compL ℝ X E X).flip (inr ℝ X X)
  have hv := vec_smooth k hk hkP p
  have he : qJoint k p=(fun z=>(precisionGain p)⁻¹ • K (fderiv ℝ (vec k p) z)) := by
    funext z
    have hd := (((hv.differentiable_one z).hasFDerivAt).comp z.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) z.1 z.2)).fderiv
    change fderiv ℝ (fun y : X=>vec k p (z.1,y)) z.2 =
      (fderiv ℝ (vec k p) z).comp (inr ℝ X X) at hd
    rw [qJoint,hd]
    rfl
  have hc : Continuous (fun z : E=>K (fderiv ℝ (vec k p) z)) :=
    K.continuous.comp (hv.continuous_fderiv (by norm_num))
  rw [he]
  exact hc.const_smul ((precisionGain p)⁻¹ : ℝ)

theorem jointDiag_continuous (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (p : ℝ) (v : X) : Continuous (jointDiag k p v) := by
  have h := (qJoint_continuous k hk hkP p).clm_apply (continuous_const (y:=v))
  exact ((h.inner continuous_const).add continuous_const).div_const _

/-- The observation is the genuine p-clock momentum read of phase Λ.
Joint measurability comes from the already-real native C² k, not
an unproved joint continuity claim for the conditional posterior. -/
theorem observed_diag (Λ : Measure E) [IsProbabilityMeasure Λ]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    {p : ℝ} (hp : 10≤p)
    (hK : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k) (v : X) :
    (∫⁻ z,ENNReal.ofReal (jointDiag k p v z)
      ∂momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))) ≤
      ENNReal.ofReal (p⁻¹*‖v‖^2) := by
  let β := precisionGain p
  let r := √p⁻¹
  have hp₀ : 0<p := by linarith
  have hP : (1+p)^2≠0 := (pow_pos (by linarith : 0<1+p) 2).ne'
  obtain ⟨hβ,hβsq,_⟩ := gain_data hp₀
  have hβ₁ : β≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using hβsq.le)
  have hr : 0<r := Real.sqrt_pos.mpr (inv_pos.mpr hp₀)
  have hr2 : r^2=p⁻¹ := Real.sq_sqrt (inv_pos.mpr hp₀).le
  let H := fun z=>ENNReal.ofReal (jointDiag k p v z)
  have hm : Measurable H := (jointDiag_continuous k hk hkP p v).measurable.ennreal_ofReal
  change (∫⁻ z,H z ∂momentumObservedLaw Λ β (√(1-β^2))) ≤ _
  rw [actual_observed_cond Λ hβ hβ₁,Measure.lintegral_compProd hm]
  calc
    _ ≤ ∫⁻ _ : X,ENNReal.ofReal (p⁻¹*‖v‖^2) ∂Λ.fst := by
      apply lintegral_mono_ae
      filter_upwards [conditional_q Λ k hk hkP hp hK] with x hx
      let μ := Λ.condKernel x
      rw [show fibre Λ.condKernel β x=retainedLaw μ β from fibre_eq _ hβ hβ₁ x,
        actual_precision_law_pullback μ hp₀]
      have hmₓ : Measurable (fun b : X=>H (x,b)) :=
        hm.comp (measurable_const.prodMk measurable_id)
      have hScale : Measurable (fun y : X=>β • y) := by fun_prop
      change (∫⁻ b,H (x,b) ∂(observedLaw μ r).map (fun y=>β • y)) ≤ _
      rw [lintegral_map hmₓ hScale]
      have he (y : X) : H (x,β • y) = ENNReal.ofReal (covarianceBilin (posterior μ r y) v v) := by
        change ENNReal.ofReal (jointDiag k p v (x,β • y)) = _
        apply congrArg ENNReal.ofReal
        unfold jointDiag
        rw [hx,sourceQ_covariance Λ hp₀ x y v v,real_inner_self_eq_norm_sq]
        rw [sub_add_cancel,mul_div_cancel_left₀ _ hP]
      change (∫⁻ y,H (x,β • y) ∂observedLaw μ r) ≤ _
      simp_rw [he]
      simpa only [hr2] using posterior_predictor_direction μ hr v
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

/-- The same directional covariance risk on the unchanged raw observation
law used by the true initial-tested expectation. -/
theorem raw_diag (Λ : Measure E) [IsProbabilityMeasure Λ] (μ : Measure (State d m))
    (b : Fin m→ℝ)
    (hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    {p : ℝ} (hp : 10≤p)
    (hK : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k)
    (hμ : μ=densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace m d)))
      (fun y=>k (WithLp.toLp 2 (rawRead b y)))) (v : X) :
    (∫⁻ y,ENNReal.ofReal (jointDiag k p v (rawRead b y)) ∂μ)≤ENNReal.ofReal (p⁻¹*‖v‖^2) := by
  rw [←lintegral_map (jointDiag_continuous k hk hkP p v).measurable.ennreal_ofReal
    (rawRead_meas b),mapped_raw b hb Λ μ _ k hk.continuous.measurable hK hμ]
  exact observed_diag Λ k hk hkP hp hK v

#print axioms observed_diag
#print axioms raw_diag
end
end ColdStartV13.VisitInitialJointRegressionRisk
