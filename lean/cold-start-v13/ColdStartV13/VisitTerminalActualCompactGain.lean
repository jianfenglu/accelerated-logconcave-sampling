import ColdStartV13.VisitTerminalCompactPhysicalPull
import ColdStartV13.VisitTerminalLiveGainChart
import ColdStartV13.VisitTerminalJointFactor
namespace ColdStartV13.VisitTerminalActualCompactGain
open Set Real ContinuousLinearMap
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitTerminalObservedImpulseEnvelope
open ColdStartV13.VisitTerminalUniformAffineEnvelope ColdStartV13.VisitTerminalSignedNativeNumerator
open ColdStartV13.VisitFiniteGaussianProjection
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 750000
variable {X V G E:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X]
 [NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V]
 [NormedAddCommGroup G][InnerProductSpace ℝ G][FiniteDimensional ℝ G]
 [NormedAddCommGroup E][NormedSpace ℝ E]

/-- Totalize only the auxiliary inverse chart; on the entire admissible
window its variance is exactly the original physical row variance. -/
def safeStd (s:ℝ):ℝ:=if s^2<1 then √(1-s^2) else 1

theorem safePos (s:ℝ):0<safeStd s:=by
  unfold safeStd
  split
  · exact sqrt_pos.mpr (by linarith)
  · exact zero_lt_one

def chart (C:X×V→L[ℝ]G)(s:ℝ):((X×V)×G)≃L[ℝ]((X×G)×V):=
  shear (s • C) (safeStd s) (safePos s).ne'

/-- Uniform common cap along the literal physical gain parameter. Both
bounds below use the full upper window, without cutting it at 1/h. -/
theorem actual (C:X×V→L[ℝ]G){χ h a v:ℝ}(hχ:0≤χ)(hχ':χ≤128/127)(hh:0≤h)(hh':h≤1/10)
    (ha:10≤a)(hav:a≤v)(hv:h*(v+2)≤3/2)
    (p:((X×V)×G)→ℝ)(hp:TameRatio p 1)(F:((X×V)×G)→E)(hF:ContDiff ℝ ∞ F)(hFR:Relative F p):
    let β:=scaledGain χ h
    let T:=fun q=>(chart C (β q)).symm
    let g:=fun q x=>p (T q x)
    let f:=fun q x=>F (T q x)
    (∀q∈Icc a v,∀z, (chart C (β q)) z=( (z.1.1,β q • C z.1+√(1-(β q)^2) • z.2), z.1.2)) ∧
    (∃B L κ b:ℝ,0<B ∧ 0<L ∧ 0<κ ∧ 0<b ∧
      (∀q∈Icc a v,∀x,g q x≤B*exp (-κ*‖x‖^2)) ∧
      (∀q∈Icc a v,∀x,L*exp (-b*‖x‖^2)≤g q x)) ∧
    (∀n:ℕ,∃A≥0,∃d:ℕ,∀q∈Icc a v,∀x,‖iteratedFDeriv ℝ n (f q) x‖≤A*(1+‖x‖)^d*g q x):=by
  intro β T g f
  let δ:=√(3/(4*(1+v)))
  have hv₀:0<1+v:=by linarith
  have hδ:0<δ:=sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (by norm_num) hv₀))
  have H(q:ℝ)(hq:q∈Icc a v):=scaled_gain_bounds hχ hχ' hh hh' (ha.trans hq.1)
    ((mul_le_mul_of_nonneg_left (show q+2≤v+2 by linarith [hq.2]) hh).trans hv)
  have hhq(q:ℝ)(hq:q∈Icc a v):β q^2<1 := by
    have h:= (H q hq).2.2.1
    change 3/(4*(1+q))≤1-(β q)^2 at h
    have hq₀:0<1+q:=by linarith [hq.1]
    have h₀:0<3/(4*(1+q)):=div_pos (by norm_num) (mul_pos (by norm_num) hq₀)
    linarith
  have hstd(q:ℝ)(hq:q∈Icc a v):safeStd (β q)=√(1-(β q)^2):=by simp [safeStd,hhq q hq]
  have hσ(q:ℝ)(hq:q∈Icc a v):δ≤safeStd (β q) ∧ safeStd (β q)≤1:=by
    rw [hstd q hq]
    constructor
    · apply sqrt_le_sqrt
      have hden:0<4*(1+q):=by linarith [hq.1]
      exact (div_le_div_of_nonneg_left (by norm_num) hden
        (by linarith [hq.2])).trans (H q hq).2.2.1
    · simpa only [sqrt_one] using sqrt_le_sqrt (show 1-(β q)^2≤1 by nlinarith only [sq_nonneg (β q)])
  have hc(q:ℝ)(hq:q∈Icc a v):‖β q • C‖≤‖C‖:=by
    refine (ContinuousLinearMap.opNorm_smul_le (β q) C).trans ?_
    rw [Real.norm_of_nonneg (H q hq).1.le]
    apply mul_le_of_le_one_left (norm_nonneg C)
    by_contra! h
    exact (not_le_of_gt (hhq q hq)) (by simpa using pow_le_pow_left₀ zero_le_one h.le 2)
  refine ⟨?_,?_⟩
  · intro q hq z
    change ((z.1.1,β q • C z.1+safeStd (β q) • z.2),z.1.2)=_
    rw [hstd q hq]
  · have Hf(q:ℝ)(hq:q∈Icc a v):=VisitTerminalPhysicalObservationChartBounds.actual (β q • C) (safePos (β q))
    exact pull (Icc a v) T (P:=1+δ⁻¹*(1+‖C‖)) (R:=2+‖C‖)
      (le_add_of_nonneg_right (by positivity)) (by linarith [norm_nonneg C])
      (fun q hq=>(Hf q hq).2.trans (by
        have hC:1+‖β q • C‖≤1+‖C‖:=by linarith only [hc q hq]
        have hm:=mul_le_mul (inv_anti₀ hδ (hσ q hq).1) hC
          (by positivity:0≤1+‖β q • C‖) (inv_nonneg.mpr hδ.le)
        linarith only [hm]))
      (fun q hq=>(Hf q hq).1.trans (by linarith [hc q hq,(hσ q hq).2]))
      p hp F hF hFR

/-- Equality of standard deviations for the physical row; the gain enters
the variance, rather than being removed by a change in OU time. -/
theorem physical_noise {χ h p:ℝ}(hχ:0≤χ)(hχ':χ≤128/127)(hh:0≤h)(hh':h≤1/10)
    (hp:10≤p)(hP:h*(p+2)≤3/2):
    safeStd (scaledGain χ h p)=VisitTerminalRankLift.gain p*√(1/p-χ*h^2):=by
  have hp₀:0<p:=by linarith
  have H:=scaled_gain_bounds hχ hχ' hh hh' hp hP
  have hv:0<1-(scaledGain χ h p)^2:=
    (div_pos (by norm_num:0<(3:ℝ)) (by positivity)).trans_le H.2.2.1
  have hs:(scaledGain χ h p)^2<1:=by linarith
  have hu:=VisitTerminalJointFactor.usable hχ hχ' hh hh' hp hP
  have eq:1-(scaledGain χ h p)^2=(VisitTerminalRankLift.gain p*√(1/p-χ*h^2))^2:=by
    rw [scaled_gain_sq hχ hp,mul_pow,VisitTerminalJointFactor.gain_sq hp₀,sq_sqrt hu.le]
    field_simp
    ring
  rw [show safeStd (scaledGain χ h p)=√(1-(scaledGain χ h p)^2) by simp [safeStd,hs],eq,sqrt_sq (mul_nonneg (VisitTerminalJointFactor.gain_pos hp₀).le (sqrt_nonneg _))]

end
end ColdStartV13.VisitTerminalActualCompactGain
#print axioms ColdStartV13.VisitTerminalActualCompactGain.actual
#print axioms ColdStartV13.VisitTerminalActualCompactGain.physical_noise
