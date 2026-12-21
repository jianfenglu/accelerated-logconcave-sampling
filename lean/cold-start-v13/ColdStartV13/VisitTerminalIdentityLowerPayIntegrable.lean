import ColdStartV13.VisitTerminalFrameLowerObservationMoment
import ColdStartV13.VisitTerminalLowerPayPolynomial
namespace ColdStartV13.VisitTerminalIdentityLowerPayIntegrable
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.VisitRetainedOUProjection (retainedLower)
open ColdStartV13.VisitPositionMixedScore (posScore)
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 650000
variable {I:Type*}[Fintype I][DecidableEq I]
local notation "X"=>V I

/-- Qualitative local L1 on the identical physical frame, using its
actual identity multiplier and literal signed coordinate sum, hence
avoiding transport of the deep generic hard/easy expressions. -/
theorem actual (D:Frame I I){a v p σ η:ℝ}(r:Regular D a v σ η)
    (hv:v∈Icc (a+2) (a+3))(hp:p∈Icc a (a+1))
    (hN:D.N=(fun _=>ContinuousLinearMap.id ℝ X))(hP:Measurable (D.pay v p)):
    let μ:=retainedLower D.μ (time D.gain v p)
    Integrable (D.pay v p) μ ∧
    Integrable (fun z:X×X=>inner ℝ (posScore (D.lo v p) z) (D.φ p z)) μ:=by
  intro μ
  have hm:=VisitTerminalFrameLowerObservationMoment.observedMoment D r hv hp
  have hdp:Differentiable ℝ (D.φ p):=(r.prim p hp).fC.differentiable (by norm_num)
  obtain ⟨C,_,n,hC⟩:=VisitTerminalLowerPayPolynomial.actual D r hp hN hdp
  have ip:Integrable (D.pay v p) μ:=
    PolynomialMoment.integrable_of_growth hm hP.aestronglyMeasurable (C:=C) n
      (ae_of_all _ (fun z=>by simpa only [Real.norm_eq_abs] using hC z))
  have hU:=(r.prim p hp).uP
  have hF:=(r.prim p hp).fP
  obtain ⟨U,_,j,hj⟩:=hU.2.1
  obtain ⟨F,_,k,hk⟩:=hF.2.1
  have H:Continuous (fun z:X×X=>inner ℝ (posScore (D.lo v p) z) (D.φ p z)):=
    hU.1.continuous.inner hF.1.continuous
  refine ⟨ip,PolynomialMoment.integrable_of_growth hm H.aestronglyMeasurable
    (C:=U*F) (j+k) (ae_of_all _ fun z=>?_ )⟩
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hj z) (hk z) (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [pow_add]
  ring
end
end ColdStartV13.VisitTerminalIdentityLowerPayIntegrable
#print axioms ColdStartV13.VisitTerminalIdentityLowerPayIntegrable.actual
