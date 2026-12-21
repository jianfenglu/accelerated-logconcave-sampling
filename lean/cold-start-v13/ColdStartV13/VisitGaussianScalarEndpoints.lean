import ColdStartV13.V13SignedAngularOrderedLaw
import ColdStartV13.GainSkewScalar
import ColdStartV13.VisitGaussianTrueClockRMS
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainBackward
open ColdStartV13.GainWeakTime ColdStartV13.GainFieldLipschitz
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.CurvatureBridge ColdStartV13.ForceMixing
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.RegSpaceForceIdentity ColdStartV13.GainSkewScalar
open ColdStartV13.SignedAngularOrderedLaw
open private ColdStartV13.GainGlobal.trajectories_gronwall from ColdStartV13.GainGlobal
namespace ColdStartV13.VisitGaussianScalarEndpoints
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "Path"=>C(UnitInterval,E)

theorem hforce (μ:Measure E) (F:E→ℝ) (r:ℝ) (x:E) (s:ℝ) (z:E×E):
    pairForce μ F r x (s,0) z=axisForce μ F r x s z.1:=by simp [pairForce,radius,axisForce,smul_smul]
theorem vforce (μ:Measure E) (F:E→ℝ) (r:ℝ) (x:E) (s:ℝ) (z:E×E):
    pairForce μ F r x (0,s) z=axisForce μ F r x s z.2:=by simp [pairForce,radius,axisForce,smul_smul]

private theorem force_actual {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1) (Y Q:Path)
    (hQ:∀u,Q u=posteriorForce (scaledPotential U a) (width r t θ u) (Y u)):
    ∀u,Q u=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) (width r t θ u) (Y u):=by
  let F:=scaledPotential U a
  let μ:=gibbs F
  have hInt:=scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let a₀:NNReal:=⟨a,ha.le⟩
  have hF:ContDiff ℝ 1 F:=hU.comp (show ContDiff ℝ 1 (fun v:E=>Real.sqrt a • v) by fun_prop)
  have hFL:LipschitzWith a₀ (gradient F):=lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  intro u
  have hpos:0<width r t θ u:=(width_bounds hr hr1 hd u).1.trans_le (width_bounds hr hr1 hd u).2.1
  rw [hQ u,posteriorForce,meanForce_eq_gradient_smoothed hF hFL hInt hpos]

/-- Literal force at the endpoint of the horizontal single leg. The scalar
trajectory may be any selected one solving the original equation, so the
same S and φ used by the stationary clock and Mark discrepancy are allowed. -/
theorem horizontal {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hs:0≤s) (hd:s^2<1) (x w g:E) (Y Q:Path)
    (hY:Y=affine r s 0 (packed x w g)+orderedOp r s 0 Q)
    (hQ:∀u,Q u=posteriorForce (scaledPotential U a) (width r s 0 u) (Y u))
    (S:ℝ→E) (h₀:S 0=w)
    (hS:∀v∈Icc 0 s,HasDerivWithinAt S
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r (r • x) v (S v)) (Icc 0 s) v):
    Q ⟨1,by norm_num⟩=axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r (r • x) s (S s):=by
  let F:=scaledPotential U a
  let μ:=gibbs F
  have hDisk:s^2+(0:ℝ)^2<1:=by simpa using hd
  have hQ':=force_actual hk ha hr hr1 hU hsc hLip x₀ hmode hDisk Y Q hQ
  let I:=Icc (1/2:ℝ) 1
  let m:UnitInterval:=⟨1/2,by norm_num⟩
  let e:UnitInterval:=⟨1,by norm_num⟩
  let T:=fun u:ℝ=>s*(2*u-1)
  let O:=fun u:ℝ=>obs r s 0 w g Q (projIcc (0:ℝ) 1 zero_le_one u)
  let P:=fun u:ℝ=>(S (T u),g)
  have hmap:MapsTo T I (Icc 0 s):=by
    intro u hu;change s*(2*u-1)∈Icc 0 s
    exact ⟨mul_nonneg hs (by linarith [hu.1]),mul_le_of_le_one_right hs (by linarith [hu.2])⟩
  have hT(u):HasDerivAt T (2*s) u:=by
    simpa only [T,id_eq,mul_one,sub_zero,mul_comm s 2] using ((((hasDerivAt_id u).const_mul (2:ℝ)).sub_const 1).const_mul s)
  have dP(u)(hu:u∈I):HasDerivWithinAt P (actualVelocity μ F r (r • x) (gainH s 0) u (P u)) I u:=by
    have d:=((hS _ (hmap hu)).scomp u (hT u).hasDerivWithinAt hmap).prodMk (hasDerivWithinAt_const u I g)
    change HasDerivWithinAt P ((deriv (gainH s 0) u).1 • (-r • pairForce μ F r (r • x) (gainH s 0 u) (P u)),(deriv (gainH s 0) u).2 • (-r • pairForce μ F r (r • x) (gainH s 0 u) (P u))) I u
    rw [gainH_deriv];simp only [gainH,hforce,zero_smul];exact d
  obtain ⟨K,_,hK,_⟩:=leg_law hk ha hr hr1 hU hsc hLip x₀ hmode (r • x) (gainH s 0) (gainH_smooth s 0) (show (1/2:ℝ)<1 by norm_num) (fun _ hu=>gainH_disk hDisk hu)
  have hO:=fun u hu=>obs_horizontal_ode r s 0 x w g F Y Q hY hQ' u hu
  have hh:=ColdStartV13.GainGlobal.trajectories_gronwall hK dP hO 1 (show (1:ℝ)∈I by norm_num [I])
  have hm:projIcc (0:ℝ) 1 zero_le_one (1/2)=m:=projIcc_of_mem _ m.2
  have he:projIcc (0:ℝ) 1 zero_le_one 1=e:=projIcc_of_mem _ e.2
  have O₀:O (1/2)=(w,g):=by dsimp only [O];rw [hm,obs_vertical _ _ _ _ _ _ _ (by norm_num [m])];simp
  have P₀:P (1/2)=(w,g):=by simp [P,T,h₀]
  change dist (P 1) (O 1)≤dist (P (1/2)) (O (1/2))*_ at hh
  rw [P₀,O₀,dist_self,zero_mul,dist_le_zero] at hh
  have hEnd:obs r s 0 w g Q e=(S s,g):=by
    change P 1=obs r s 0 w g Q (projIcc 0 1 zero_le_one 1) at hh
    rw [he] at hh;simpa [P,T,show (2:ℝ)-1=1 by norm_num] using hh.symm
  have hgain:(s,0)=(orderedGain s 0 false e,orderedGain s 0 true e):=by simp [orderedGain,e,horizRamp,vertRamp,show (2:ℝ)-1=1 by norm_num]
  have xeq:=pairForce_obs r s 0 x w g F Y Q hY hQ' e hgain
  rw [hEnd,hforce] at xeq;exact xeq.symm
end
end ColdStartV13.VisitGaussianScalarEndpoints
#print axioms ColdStartV13.VisitGaussianScalarEndpoints.horizontal
