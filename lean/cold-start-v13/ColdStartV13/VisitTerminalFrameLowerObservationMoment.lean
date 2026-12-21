import ColdStartV13.VisitGeneralObservedSide
namespace ColdStartV13.VisitTerminalFrameLowerObservationMoment
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitHardActualSource
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity)
open ColdStartV13.VisitRetainedPositionScore
open ColdStartV13.VisitRetainedKernelLaw ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitGeneralGainClock
open ColdStartV13.VisitPositionMixedScore (momScore posScore)
open ColdStartV13.VisitHardClosedIdentity (hard)
open ColdStartV13.VisitActualEasyRead (easy)
open ColdStartV13.VisitOUPositionPolynomial (observedPair_norm_le)
open ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ComparisonMomentStep (prod_hasMoment std_hasMoment)
open scoped ContDiff ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1100000
variable {I:Type*}[Fintype I][DecidableEq I]
local notation "X"=>V I
local notation "S"=>X×X

/-- The lower OU read of the same fixed-N frame still has an exponential
square moment. No ratio estimate on that lower law is needed. -/
theorem observedMoment (D:Frame I I){a v p σ η:ℝ}(r:Regular D a v σ η)
    (hv:v∈Icc (a+2) (a+3))(hp:p∈Icc a (a+1)):
    let μ:=retainedLower D.μ (time D.gain v p)
    HasMoment μ:=by
  intro μ
  let _:IsProbabilityMeasure D.μ:=inferInstanceAs (IsProbabilityMeasure (D.ν ⊗ₘ D.Hi))
  have hv':v∈Icc a v:=⟨by linarith [hv.1],le_rfl⟩
  have hβ:(D.gain v)^2<1:=by have H:=(r.chart.bounds hv').1;linarith
  obtain ⟨b,hb,C₀,hC₀,hTail⟩:=r.highTail
  let q:=fun z:S=>ENNReal.ofReal (exp (-D.J z.1)*(stdDensity z.2*exp (D.upper v z.1 z.2)))
  have hμ:=upper_joint_density D.ν D.Hi D.κ D.A D.J r.marginalMeas
    D.J2.continuous.measurable r.marginalLaw (D.gain v) hβ r.upperSmooth.continuous.measurable r.high
  have hMom:HasMoment D.μ:=by
    change HasMoment (D.ν ⊗ₘ D.Hi)
    rw [hμ]
    exact VisitAdjointDensityMoment.pair_density_exponential_moment hb hC₀ q
      (hTail.mono fun _ hz=>ENNReal.ofReal_le_ofReal hz)
  let t:=time D.gain v p
  have ht:0≤t:=(attenuation r.chart.toWindow hp).1.le
  have mRead:=retainedRead_fixed_measurable (I:=I) t
  have gRead (z:S×X):‖retainedRead t z‖≤2*(1+‖z‖):=by
    have ho:=observedPair_norm_le ht z.1.2 z.2
    have hx:= (norm_fst_le z.1).trans (norm_fst_le z)
    have hy:= (norm_snd_le z.1).trans (norm_fst_le z)
    have hz:=norm_snd_le z
    change max ‖z.1.1‖ ‖OUGradientBudget.observedPair t (z.1.2,z.2)‖≤_
    exact max_le (by linarith [norm_nonneg z]) (by linarith)
  exact map_of_linear_growth mRead (prod_hasMoment hMom std_hasMoment) gRead

end
end ColdStartV13.VisitTerminalFrameLowerObservationMoment
#print axioms ColdStartV13.VisitTerminalFrameLowerObservationMoment.observedMoment
