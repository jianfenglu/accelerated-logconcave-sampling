import ColdStartV13.VisitImpulseAxisGaussianLaw
import ColdStartV13.VisitImpulseLocalLeadingClock
import ColdStartV13.GainHeatCurvatureMixing
import ColdStartV13.VisitFreshObservationMoments
import ColdStartV13.VisitCoefficientSpareViaPosition
/-! The original local spare skew component has the native input-Hessian
square price under its independent W. This is a true gain push followed
by the actual curvature mixing theorem, not a stationarity assumption. -/
namespace ColdStartV13.VisitImpulseLocalAxisCovariance
open Set MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitCoefficientCanonicalSkew ColdStartV13.VisitCoefficientConcreteMatrices
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseAxisGaussianLaw
open ColdStartV13.GainSkewScalar ColdStartV13.GaussianObservation ColdStartV13.GaussianConvolution
open ColdStartV13.ObservationVelocity ColdStartV13.VisitShift
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitCoefficientSpareViaPosition
open scoped NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

theorem input_actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x h:E):
    let μ:=gibbs (scaledPotential C.U C.a)
    let G:=fun w:E=>inner ℝ h (driftV C x hr hr1 w)
    MemLp G 2 (stdGaussian E) ∧
      (∫w,(G w)^2 ∂stdGaussian E)≤(C.a*r^2)*smoothHessian μ r x h h:=by
  intro μ G
  let F:=scaledPotential C.U C.a
  let b:=endpoint (C.q^2)
  let s:=gainScale b
  let γ:=stdGaussian E
  let T:=fun w:E=>flow C hr hr1 (x,w) b
  let ν:=(linearObservationJoint μ x r b s).fst
  let U:=out C r x
  let P:=q0 C r x
  have hI:=scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  let : IsProbabilityMeasure μ:=gibbs_probability hI
  have hb:0<b:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (gain_range C).1
  have hbb:b<1:=(gain_range C).2
  have hb₂:b^2<1:=by nlinarith only [mul_pos (sub_pos.mpr hbb) (show 0<1+b by linarith only [hb])]
  have hs:0<s:=gainScale_pos hb₂
  have hvar:s^2+b^2=1:=by
    change sqrt (1-b^2)^2+b^2=1
    rw [Real.sq_sqrt (sub_nonneg.mpr hb₂.le)]
    ring
  have hPush:Measurable T ∧ Measure.map T γ=ν:=axis_reader C hr hr1 x
  let : IsProbabilityMeasure (linearObservationJoint μ x r b s):=scalarObservation_probability μ x hr b s
  let : IsProbabilityMeasure ν:=inferInstanceAs (IsProbabilityMeasure (linearObservationJoint μ x r b s).fst)
  have hMoment:MemLp T 2 γ:=VisitFreshObservationMoments.scalar μ x hr hs hvar T hPush.1 hPush.2
  have hId:MemLp (id:E→E) 2 ν:=by
    rw [←hPush.2]
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hPush.1.aemeasurable).2 hMoment
  obtain ⟨hb₀,hLip⟩:=gain_lip C hr hr1 x
  have hU:MemLp U 2 ν:=by
    refine ((hId.norm.const_mul (C.a*(r*b))).add (memLp_const ‖U 0‖)).mono'
      hLip.continuous.stronglyMeasurable.aestronglyMeasurable ?_
    filter_upwards with z
    have hh:=hLip.norm_sub_le z 0
    change ‖U z-U 0‖≤(C.a*(r*b))*‖z-0‖ at hh
    rw [sub_zero] at hh
    exact (norm_le_norm_sub_add (U z) (U 0)).trans (add_le_add hh le_rfl)
  have hc:=GainHeatCurvatureMixing.v13_gain_curvature_mixing
    (g:=b) (s:=s) C.hk C.pars.1 hr hr1 hs hvar C.hU C.hsc C.hlip C.x₀ C.hmode x
  have hm:(∫z,U z ∂ν)=P:=hc.1
  have hCov:covariance (fun z=>inner ℝ h (U z)) (fun z=>inner ℝ h (U z)) ν≤
      (C.a*r^2)*smoothHessian μ r x h h:=hc.2.2 h
  have hMean:(∫z,inner ℝ h (U z) ∂ν)=inner ℝ h P:=by
    rw [integral_inner (hU.integrable (by norm_num)),hm]
  let K:=fun z:E=>inner ℝ h (P-U z)
  have hUcont:Continuous U:=hLip.continuous
  have hK:Continuous K:=continuous_const.inner (continuous_const.sub hUcont)
  have hP:MemLp (fun _ : E=>P) 2 ν:=memLp_const _
  have hkM:MemLp K 2 ν:=MemLp.const_inner h (hP.sub hU)
  have eG:G=K∘T:=rfl
  have hG:MemLp G 2 γ:=by
    rw [eG]
    exact hkM.comp_measurePreserving ⟨hPush.1,hPush.2⟩
  have eK(y:E):(K y)^2=(inner ℝ h (U y)-inner ℝ h P)*(inner ℝ h (U y)-inner ℝ h P):=by
    unfold K
    rw [inner_sub_right]
    ring
  refine ⟨hG,?_⟩
  calc
    _ = ∫y,(K y)^2 ∂ν:=by
      rw [←hPush.2,eG]
      have hmK:AEStronglyMeasurable (fun y:E=>K y^2) (Measure.map T γ):=
        (hK.pow 2).aestronglyMeasurable
      exact (integral_map hPush.1.aemeasurable hmK).symm
    _ = covariance (fun z=>inner ℝ h (U z)) (fun z=>inner ℝ h (U z)) ν:=by
      unfold covariance
      rw [hMean]
      exact integral_congr_ae (ae_of_all _ eK)
    _ ≤ _:=hCov
end
end ColdStartV13.VisitImpulseLocalAxisCovariance
#print axioms ColdStartV13.VisitImpulseLocalAxisCovariance.input_actual

