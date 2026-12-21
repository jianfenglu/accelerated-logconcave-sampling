import ColdStartV13.VisitTerminalCappedObservation
namespace ColdStartV13.VisitTerminalLiveGainChart
open Real Set Filter
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitGeneralGainMatrix
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitSparePrecisionSpeed
open scoped Topology
noncomputable section

def speed (p:ℝ):ℝ:=1/(2*(1+p)^2*spareVariance 0 p)

/-- The literally scaled old momentum gain meets the arbitrary-side #89 chart
on the actual capped precision windows. The factor √(1+χh²) cancels in the
log-gain derivative, not in its noise variance. -/
theorem live {χ h a v:ℝ}(hχ:0≤χ)(hχ':χ≤128/127)(hh:0≤h)(hh':h≤1/10)
    (ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hvCap:h*(v+2)≤3/2):
    Chart (scaledGain χ h) speed a v (1/8) (1/2):=by
  have bp(p:ℝ)(hp:p∈Icc a v):=scaled_gain_bounds hχ hχ' hh hh' (ha.trans hp.1)
    ((mul_le_mul_of_nonneg_left (show p+2≤v+2 by linarith [hp.2]) hh).trans hvCap)
  have hd(p:ℝ)(hp:10≤p):HasDerivAt (fun r=>log (scaledGain χ h r)) (speed p) p:=by
    have hS:0<1+χ*h^2:=by positivity
    have H:HasDerivAt (fun r=>log (√(1+χ*h^2))+spareLogGain 0 r) (speed p) p:=
      (spare_log_gain_deriv (c:=0) (by norm_num) (by norm_num) hp).const_add _
    apply H.congr_of_eventuallyEq
    have Hn:∀ᶠ r in 𝓝 p,(0:ℝ)<r:=Ioi_mem_nhds (by linarith)
    filter_upwards [Hn] with r hr
    have hR:0<r/(1+r):=by positivity
    rw [scaledGain,log_mul (sqrt_pos.mpr hS).ne' (sqrt_pos.mpr hR).ne']
    simp only [spareLogGain,spareVariance,sub_zero,sqrt_one,div_one]
  refine ⟨⟨by linarith,by linarith [hv.1],by norm_num,
    (fun p hp=>(bp p hp).1),(fun p hp=>(hd p (ha.trans hp.1)).hasDerivWithinAt),?_⟩,?_,by norm_num,?_⟩
  · intro p hp
    have hP:=ha.trans hp.1
    have h:1/(8*p^2)≤deriv (spareLogGain 0) p:=(spare_observation_bounds (c:=0) (by norm_num) (by norm_num) hP).2.2.2.1
    rw [(spare_log_gain_deriv (c:=0) (by norm_num) (by norm_num) hP).deriv] at h
    change (1/8)/p^2≤1/(2*(1+p)^2*spareVariance 0 p)
    rw [div_div]
    exact h
  · unfold scaledGain;fun_prop
  · intro p hp
    have hP:=ha.trans hp.1
    apply LE.le.trans _ (bp p hp).2.2.1
    apply (div_le_div_iff₀ (by linarith : 0<p) (by linarith : 0<4*(1+p))).2
    linarith
end
end ColdStartV13.VisitTerminalLiveGainChart
#print axioms ColdStartV13.VisitTerminalLiveGainChart.live
