import ColdStartV13.VisitGeneralGainMatrix
import ColdStartV13.VisitSparePrecisionSpeed
import ColdStartV13.VisitMomentumRegression

/-! The pre-existing §6.2 absolute spare gain is exactly the gain
required by the arbitrary-side shifted window estimate. This is never
a scaled terminal #89 family or an affine interpolation. -/
namespace ColdStartV13.VisitGainTimePhysicalGainChart
open Set Real MeasureTheory
open ColdStartV13.VisitGeneralGainMatrix ColdStartV13.VisitGeneralGainClock
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitSparePrecisionSpeed
noncomputable section

def speed (c p : ℝ) : ℝ := 1/(2*(1+p)^2*spareVariance c p)

theorem actual {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) :
    Chart (absoluteGain c) (speed c) a v (1/8) (1/2) := by
  have pos : 0<a := by linarith
  have gap : a+1<v := by linarith only [hv.1]
  have hg : Measurable (absoluteGain c) := by
    unfold absoluteGain spareVariance
    exact (Real.continuous_sqrt.measurable.comp
      ((measurable_id.div (measurable_const.add measurable_id)).sub measurable_const)).div_const _
  refine ⟨⟨pos,gap,by norm_num,?_,?_,?_⟩,hg,by norm_num,?_⟩
  · intro p hp
    have h := (spare_observation_bounds hc hc' (ha.trans hp.1)).1.1
    change (1:ℝ)/2≤absoluteGain c p at h
    exact (by norm_num : (0:ℝ)<1/2).trans_le h
  · intro p hp
    exact (spare_log_gain_deriv hc hc' (ha.trans hp.1)).hasDerivWithinAt
  · intro p hp
    have hp' := ha.trans hp.1
    have h := (spare_observation_bounds hc hc' hp').2.2.2.1
    rw [(spare_log_gain_deriv hc hc' hp').deriv] at h
    simpa only [speed,div_div] using h
  · intro p hp
    simpa only [absoluteGain,div_div] using (spare_observation_bounds hc hc' (ha.trans hp.1)).2.2.1

#print axioms actual
end
end ColdStartV13.VisitGainTimePhysicalGainChart
