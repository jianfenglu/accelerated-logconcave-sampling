import ColdStartV13.VisitGaussianScalarEndpoints
import ColdStartV13.VisitGaussianActualSpareRead
import ColdStartV13.VisitRMS
open Set Filter Finset MeasureTheory
namespace ColdStartV13.VisitGaussianInitialScalarReduction
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.ComparisonTableTree ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitInitialMarkedReadWeights ColdStartV13.VisitGaussianInitialMismatch
noncomputable section
variable {ι:Type} [Fintype ι]
variable {p:ℕ} {q L:ℝ}
local notation "X"=>V ι

def time (p:ℕ) (i:Clock p):ℝ:=node ((2^p)^2) i/2
def trueCenter (p:ℕ) (x:X) (S:ℝ→X→X) (i:Clock p) (z:X):X:=x+time p i • S (time p i) z

/-- At the real Fejér collocation nodes the entire initial center residual
is exactly t_i times its unperturbed position read error, including the
two padded endpoint nodes. It has no independently assumed error budget. -/
theorem node (F:Frame p q L X) (x:X) (S:ℝ→X→X) (i:Clock p) (z:X):
    let Y:=trueCenter p x S
    let v:=time p i
    nodeError F x Y i z=v • readError F Y v false (S v) z:=by
  intro Y v
  let n:=Quadrature.node ((2^p)^2) i
  have e:2*v=n:=by dsimp [v,time,n];ring
  have h(j):rootMatrix p i j=v*initialWeight p (2*v) j:=by
    rw [e]
    exact (initialWeight_scaled p n j).symm
  change (x+v • z+∑j,rootMatrix p i j • forceRef F Y j z)-(x+v • S v z)=_
  change _=v • ((z+∑j,initialWeight p (2*v) j • forceRef F Y j z)-S v z)
  simp only [h,smul_sub,smul_add,Finset.smul_sum,smul_smul];abel

theorem node_rms (F:Frame p q L X) (x:X) (S:ℝ→X→X) (μ:Measure X) (i:Clock p):
    let Y:=trueCenter p x S
    let v:=time p i
    rms μ (nodeError F x Y i)=v*rms μ (readError F Y v false (S v)):=by
  intro Y v
  have h:v∈Icc (0:ℝ) (1/2):=by
    obtain ⟨h₀,h₁⟩:=node_mem_unitInterval ((2^p)^2) (i:ℕ)
    constructor <;> dsimp [v,time] <;> linarith
  have he:nodeError F x Y i=v • readError F Y v false (S v):=funext (node F x S i)
  rw [he]
  exact (VisitRMS.rms_smul μ v _).trans (by rw [abs_of_nonneg h.1];rfl)
end
end ColdStartV13.VisitGaussianInitialScalarReduction
#print axioms ColdStartV13.VisitGaussianInitialScalarReduction.node_rms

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
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
open ColdStartV13.VisitGaussianScalarEndpoints
namespace ColdStartV13.VisitGaussianVerticalEndpoint
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "Path"=>C(UnitInterval,E)

theorem vertical {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hs:0≤s) (hd:s^2<1) (x w g:E) (Y Q:Path)
    (hY:Y=affine r 0 s (packed x w g)+orderedOp r 0 s Q)
    (hQ:∀u,Q u=posteriorForce (scaledPotential U a) (width r 0 s u) (Y u))
    (S:ℝ→E) (h₀:S 0=g)
    (hS:∀v∈Icc 0 s,HasDerivWithinAt S
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r (r • x) v (S v)) (Icc 0 s) v):
    Q ⟨1,by norm_num⟩=axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r (r • x) s (S s):=by
  let F:=scaledPotential U a
  let μ:=gibbs F
  have hDisk:(0:ℝ)^2+s^2<1:=by simpa using hd
  have hQ':=ColdStartV13.VisitGaussianScalarEndpoints.force_actual hk ha hr hr1 hU hsc hLip x₀ hmode hDisk Y Q hQ
  let I:=Icc (0:ℝ) (1/2)
  let b:UnitInterval:=⟨0,by norm_num⟩
  let m:UnitInterval:=⟨1/2,by norm_num⟩
  let e:UnitInterval:=⟨1,by norm_num⟩
  let T:=fun u:ℝ=>2*s*u
  let O:=fun u:ℝ=>obs r 0 s w g Q (projIcc (0:ℝ) 1 zero_le_one u)
  let P:=fun u:ℝ=>(w,S (T u))
  have hmap:MapsTo T I (Icc 0 s):=by
    intro u hu;change 2*s*u∈Icc 0 s
    refine ⟨mul_nonneg (by positivity) hu.1,?_⟩
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr hu.2)]
  have hT(u):HasDerivAt T (2*s) u:=by
    simpa only [T,id_eq,mul_one] using (hasDerivAt_id u).const_mul (2*s)
  have dP(u)(hu:u∈I):HasDerivWithinAt P (actualVelocity μ F r (r • x) (gainV s) u (P u)) I u:=by
    have d:=(hasDerivWithinAt_const u I w).prodMk ((hS _ (hmap hu)).scomp u (hT u).hasDerivWithinAt hmap)
    change HasDerivWithinAt P ((deriv (gainV s) u).1 • (-r • pairForce μ F r (r • x) (gainV s u) (P u)),(deriv (gainV s) u).2 • (-r • pairForce μ F r (r • x) (gainV s u) (P u))) I u
    rw [gainV_deriv];simp only [gainV,vforce,zero_smul];exact d
  obtain ⟨K,_,hK,_⟩:=leg_law hk ha hr hr1 hU hsc hLip x₀ hmode (r • x) (gainV s) (gainV_smooth s) (show (0:ℝ)<1/2 by norm_num) (fun _ hu=>gainV_disk (t:=0) hDisk hu)
  have hO:=fun u hu=>obs_vertical_ode r 0 s x w g F Y Q hY hQ' u hu
  have hh:=ColdStartV13.GainGlobal.trajectories_gronwall hK dP hO (1/2) (show (1/2:ℝ)∈I by norm_num [I])
  have hb:projIcc (0:ℝ) 1 zero_le_one 0=b:=projIcc_of_mem _ b.2
  have hm:projIcc (0:ℝ) 1 zero_le_one (1/2)=m:=projIcc_of_mem _ m.2
  have O₀:O 0=(w,g):=by dsimp only [O];rw [hb,obs_vertical _ _ _ _ _ _ _ (by norm_num [b])];simp [b]
  have P₀:P 0=(w,g):=by simp [P,T,h₀]
  change dist (P (1/2)) (O (1/2))≤dist (P 0) (O 0)*_ at hh
  rw [P₀,O₀,dist_self,zero_mul,dist_le_zero] at hh
  have hMid:obs r 0 s w g Q m=(w,S s):=by
    change P (1/2)=obs r 0 s w g Q (projIcc 0 1 zero_le_one (1/2)) at hh
    rw [hm] at hh;simpa only [P,T,show 2*s*(1/2)=s by ring] using hh.symm
  have hEnd:obs r 0 s w g Q e=obs r 0 s w g Q m:=by
    rw [obs_horizontal _ _ _ _ _ _ _ (by norm_num [e]),obs_horizontal _ _ _ _ _ _ _ (by norm_num [m])];simp
  have hgain:(0,s)=(orderedGain 0 s false e,orderedGain 0 s true e):=by simp [orderedGain,e,horizRamp,vertRamp]
  have xeq:=pairForce_obs r 0 s x w g F Y Q hY hQ' e hgain
  rw [hEnd,hMid,vforce] at xeq;exact xeq.symm
end
end ColdStartV13.VisitGaussianVerticalEndpoint
#print axioms ColdStartV13.VisitGaussianVerticalEndpoint.vertical

open Finset Set Filter MeasureTheory
open ColdStartV13.VisitGaussianClockInterpolate ColdStartV13.QuadratureTensor
namespace ColdStartV13.VisitGaussianFitPrecision
noncomputable section

private theorem dct {m:ℕ} (hm:0<m) (k:ℕ):
    (1+valueNorm (m^2))*(2/((m^2:ℕ):ℝ)^(k+1)) ≤ 6/(m:ℝ)^(2*k):=by
  let y:ℝ:=(m:ℝ)^2
  have hm':1≤(m:ℝ):=by exact_mod_cast (show 1≤m by omega)
  have hy:1≤y:=one_le_pow₀ hm'
  have hpos:0<y:=zero_lt_one.trans_le hy
  have h: (1+2*y)*(2/(y^(k+1)))≤6/y^k:=by
    rw [pow_succ,div_mul_eq_div_div]
    apply (le_div_iff₀ (pow_pos hpos k)).2
    have e:(1+2*y)*(2/(y^k)/y)*y^k=(1+2*y)*2/y:=by field_simp
    rw [e]
    apply (div_le_iff₀ hpos).2
    linarith
  simpa only [valueNorm,Nat.cast_pow,y,pow_mul] using h

/-- Deterministic finite precision, without asymptotic symbols: taking the
largest available coefficient on the quadratic clock grid pays every
specified power of the manuscript's ε₀=2^-L. -/
theorem finite_price {d:ℕ} {Λ A:ℝ} {m L k B:ℕ} (hm:0<m) (hL:3≤L)
    (hdepth:k+5+L≤4*k) (hd:(d:ℝ)≤(2:ℝ)^L) (hA:0≤A)
    (hbase:16*Λ^4*(192:ℝ)^2≤m) (hcoef:16*Λ^2*(192:ℝ)^2*A≤m)
    (hscale:(2:ℝ)^(B+3)≤m):
    let D:=(1+valueNorm (m^2))*(2/((m^2:ℕ):ℝ)^(k+1))
    ((d:ℝ)/4)*D^2*(2*Kprice Λ 192 A (k+3)+Kprice Λ 192 A (k+4))≤((2:ℝ)^L)⁻¹^B:=by
  intro D
  have hm':1≤(m:ℝ):=by exact_mod_cast (show 1≤m by omega)
  have hmp:0<(m:ℝ):=zero_lt_one.trans_le hm'
  have step(n:ℕ):Kprice Λ 192 A n≤(m:ℝ)^(n+1):=by
    rw [Kprice,pow_succ (m:ℝ) n]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbase n) hcoef (by positivity) (pow_nonneg hmp.le n)
  have ht:2*Kprice Λ 192 A (k+3)+Kprice Λ 192 A (k+4)≤3*(m:ℝ)^(k+5):=by
    have h:=step (k+3)
    have g:=step (k+4)
    have hl:(m:ℝ)^((k+3)+1)≤(m:ℝ)^(k+5):=pow_le_pow_right₀ hm' (by omega)
    linarith only [h,hl,g]
  have hn:D^2≤(6/(m:ℝ)^(2*k))^2:=(sq_le_sq₀ (by dsimp [D,valueNorm];positivity) (by positivity)).2 (dct hm k)
  have H:((d:ℝ)/4)*D^2*(2*Kprice Λ 192 A (k+3)+Kprice Λ 192 A (k+4))≤27*(d:ℝ)/(m:ℝ)^L:=by
    calc _≤((d:ℝ)/4)*(6/(m:ℝ)^(2*k))^2*(3*(m:ℝ)^(k+5)):=mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity)) ht (by unfold Kprice;positivity) (by positivity)
         _=27*(d:ℝ)*(m:ℝ)^(k+5)/(m:ℝ)^(4*k):=by
            rw [div_pow,←pow_mul];rw [show 2*k*2=4*k by omega];ring
         _≤27*(d:ℝ)/(m:ℝ)^L:=by
            apply (div_le_div_iff₀ (pow_pos hmp _) (pow_pos hmp _)).2
            calc _=27*(d:ℝ)*(m:ℝ)^(k+5+L):=by rw [pow_add];ring
                 _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm' hdepth) (by positivity)
  have hh:27≤((2:ℝ)^L)^2:=by
    have h8: (2:ℝ)^3≤(2:ℝ)^L:=pow_le_pow_right₀ (by norm_num) hL
    norm_num at h8;nlinarith only [h8,sq_nonneg ((2:ℝ)^L-8)]
  have hs:((2:ℝ)^L)^(B+3)≤(m:ℝ)^L:=by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hscale L
  apply H.trans
  rw [inv_pow,←one_div]
  apply (div_le_div_iff₀ (pow_pos hmp _) (by positivity)).2
  calc (27*(d:ℝ))*((2:ℝ)^L)^B≤((((2:ℝ)^L)^2)*(2:ℝ)^L)*((2:ℝ)^L)^B:=by gcongr
       _=((2:ℝ)^L)^(B+3):=by rw [pow_add];ring
       _≤1*(m:ℝ)^L:=by simpa using hs

/-- One concrete polynomial Sobolev calibration across the manuscript
schedule: Λ=2^17 L^3 dominates both tensor requirements, and both
the power and leading coefficient are smaller than M₀=K^A₀. -/
theorem scheduled_cap {K A₀ L B:ℕ} (hK:2≤K) (ha:128≤A₀) (hB:B+3≤A₀)
    (hL:1≤L) (hk:L≤K^3) {ρ a r:ℝ} (hρ:0≤ρ) (hρ1:ρ≤1) (ha₀:0≤a) (ha1:a≤1) (hr:0≤r) (hr1:r≤1):
    let Λ:=((2:ℝ)^17)*(L:ℝ)^3
    let A:=(ρ*a*r)^2*(2*(128*(2*(L:ℝ)+1)))^2
    1≤Λ ∧ (2*L:ℕ)≤Λ ∧
    2*(2*(L:ℝ))*(2048*(2*(L:ℝ)+1)^2)≤Λ ∧
    2*(2*(L:ℝ))*(128*(2*(L:ℝ)+1))≤Λ ∧
    16*Λ^4*192^2≤((K^A₀:ℕ):ℝ) ∧ 16*Λ^2*192^2*A≤((K^A₀:ℕ):ℝ) ∧
    (2:ℝ)^(B+3)≤((K^A₀:ℕ):ℝ):=by
  intro Λ A
  have hl:(1:ℝ)≤L:=by exact_mod_cast hL
  have hm1:(2:ℝ)≤K:=by exact_mod_cast hK
  have hm:(1:ℝ)≤K:=by linarith
  have upper:(L:ℝ)≤(K:ℝ)^3:=by exact_mod_cast hk
  have cap:(2:ℝ)^88*(L:ℝ)^12≤(K:ℝ)^A₀:=by
    calc _≤(K:ℝ)^88*((K:ℝ)^3)^12:=by gcongr
         _=(K:ℝ)^124:=by ring
         _≤_:=pow_le_pow_right₀ hm (by omega)
  have hs:2*(L:ℝ)+1≤3*(L:ℝ):=by linarith
  have hρar:ρ*a*r≤1:=by
    calc ρ*a*r≤(1:ℝ)*1*1:=by gcongr
         _=1:=by norm_num
  have hls(n m:ℕ)(hn:n≤m):(L:ℝ)^n≤(L:ℝ)^m:=pow_le_pow_right₀ hl hn
  have hΛ:1≤Λ:=by dsimp [Λ];nlinarith only [hls 0 3 (by omega)]
  refine ⟨hΛ,?_,?_,?_,?_,?_,?_⟩
  · push_cast;dsimp [Λ];nlinarith only [hls 1 3 (by omega),hl]
  · calc _≤2*(2*(L:ℝ))*(2048*(3*(L:ℝ))^2):=by gcongr
         _≤Λ:=by dsimp [Λ];nlinarith only [show 0≤(L:ℝ)^3 by positivity]
  · calc _≤2*(2*(L:ℝ))*(128*(3*(L:ℝ))):=by gcongr
         _≤Λ:=by dsimp [Λ];nlinarith only [hls 2 3 (by omega),show 0≤(L:ℝ)^2 by positivity]
  · push_cast;apply le_trans _ cap
    dsimp [Λ];nlinarith only [show 0≤(L:ℝ)^12 by positivity]
  · push_cast;apply le_trans _ cap
    dsimp [A]
    calc _≤16*Λ^2*192^2*1^2*(2*(128*(3*(L:ℝ))))^2:=by
              rw [←mul_assoc];gcongr
         _≤_:=by dsimp [Λ];nlinarith only [hls 8 12 (by omega),show 0≤(L:ℝ)^8 by positivity]
  · push_cast;exact (pow_le_pow_left₀ (by norm_num) hm1 _).trans (pow_le_pow_right₀ hm hB)
end
end ColdStartV13.VisitGaussianFitPrecision
#print axioms ColdStartV13.VisitGaussianFitPrecision.finite_price
#print axioms ColdStartV13.VisitGaussianFitPrecision.scheduled_cap

open Set Filter Finset MeasureTheory
open scoped Topology NNReal ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowGainNorm
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.RegSpacePathForces ColdStartV13.SignedAngularActualReadoutPrice
open ColdStartV13.SignedAngularRadiusCancellation ColdStartV13.RegSpaceGainAffineBudget
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13GainPhysicalRows
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.GainFieldLipschitz ColdStartV13.GainActualForwardClock ColdStartV13.CurvatureBridge
open ColdStartV13.VisitGaussianSignedRows ColdStartV13.VisitGaussianForceMatrix
open ColdStartV13.VisitGaussianPhysicalInverse ColdStartV13.ClockMatrixInverse ColdStartV13.VisitGaussianInverseSlots
open private ColdStartV13.VisitGaussianPhysicalInverse.entries_smooth from ColdStartV13.VisitGaussianPhysicalInverse
open ColdStartV13.VisitGaussianPhysicalB ColdStartV13.VisitGaussianClockKernel ColdStartV13.VisitGaussianFixedBudget
open ColdStartV13.VisitGaussianFixedCenter ColdStartV13.VisitGaussianPhysicalAxisJets
open ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianTensorSplits
open ColdStartV13.VisitGaussianNoiseCut ColdStartV13.VisitGaussianClockPowers ColdStartV13.VisitGaussianOperator
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianOutputPrice ColdStartV13.VisitGaussianCutAction
open ColdStartV13.VisitGaussianClockData ColdStartV13.VisitAllGaussianEnergy ColdStartV13.VisitGaussianMultiplier
open ColdStartV13.ClockFittedAllSlots ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianClockForce ColdStartV13.VisitGaussianClockOrbit ColdStartV13.VisitGaussianClockLie
open ColdStartV13.VisitGaussianClockIdent ColdStartV13.VisitGaussianClockPairLaw ColdStartV13.SignedAngularProductDiv
open ColdStartV13.GainSkewScalar ColdStartV13.VisitFreshSkewOrbit ColdStartV13.VisitGaussianClockRMS
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.VisitGaussianTerminalStencil
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid
open ColdStartV13.LocalResidualNodes ColdStartV13.VisitController ColdStartV13.VisitClockCancellation
namespace ColdStartV13.VisitGaussianScheduledSpareRead
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)

theorem actual {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (x:E) (δ:ℝ) (ha1:a≤1) (grade:|δ| *a*r≤(Real.sqrt (1-s^2)/2)^2)
    (hsm:a*3≤1/8) (Y Q:X→Path)
    (hY:∀p,Y p=affine r s 0 p+orderedOp r s 0 (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r s 0 u) (Y p u))
    (K A₀ L p B:ℕ) (hK:2≤K) (hA:128≤A₀) (hB:B+3≤A₀) (hL:12≤L) (hKL:L≤K^3)
    (horder:2^p=K^A₀) (hpGrid:1≤p) (hdim:(Fintype.card ι:ℝ)≤(2:ℝ)^L):
    let F:=scaledPotential U a
    let μ:=gibbs F
    let _ρ:=Real.sqrt (1-s^2)/2
    ∃ S:(E×E)→ℝ→E, ∃ φ:E≃E,
      (∀w,φ w=S (x,w) s) ∧ (∀ y,S y 0=y.2 ∧ ∀ v∈Icc 0 s,HasDerivWithinAt (S y)
        (-r • axisForce μ F r y.1 v (S y v)) (Icc 0 s) v) ∧
      let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) s) x))
      let V:=fun y:E×E=>δ • (M y.1 y.2,meanForce μ F r x-axisForce μ F r x s (φ y.1))
      ∃ Ψ:ℝ→(E×E)→E×E,(∀ z,Ψ 0 z=z) ∧
        ∀u∈Icc (0:ℝ) 1,MeasurePreserving (Ψ u) (γ₂ ι) (γ₂ ι) ∧ (∀ z,HasDerivAt (fun t=>Ψ t z) (V (Ψ u z)) u) ∧
        let R:=fun v (z:E×E)=>meanForce μ F r x-axisForce μ F r x s (φ (Ψ v z).1)
        let ε₀:=((2:ℝ)^L)⁻¹
        (∫z,‖R u z-interpolate ((2^p)^2) (fun t=>R t z) u‖^2 ∂γ₂ ι)≤4*ε₀^B ∧
        ∀T:Cube p→(E×E)→E,(∀i z,T (startIndex i) z-T (outIndex i) z=R (node ((2^p)^2) i) z)→
        (∫z,‖(∑j,((1/2:ℝ)*gRate p u j) • T j z)-(1/2:ℝ) • R u z‖^2 ∂γ₂ ι)≤ε₀^B:=by
  intro F μ ρ
  let m:=2^p
  let k:=L-5
  let Λ:=(2:ℝ)^17*(L:ℝ)^3
  let A:=(ρ*a*r)^2*(2*(128*(2*(L:ℝ)+1)))^2
  let D:=(1+valueNorm (m^2))*(2/((m^2:ℕ):ℝ)^(k+1))
  have hh:0<1-s^2:=by nlinarith only [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)]
  have hρ:0≤ρ:=by dsimp [ρ];positivity
  have hρ1:ρ≤1:=by
    dsimp [ρ]
    have h:=Real.sq_sqrt hh.le
    nlinarith only [h,sq_nonneg s,Real.sqrt_nonneg (1-s^2),sq_nonneg (Real.sqrt (1-s^2)-1)]
  have hll:=VisitGaussianFitPrecision.scheduled_cap hK hA hB (by omega:1≤L) hKL hρ hρ1 ha.le ha1 hr.le hr1
  rcases hll with ⟨h1,h2,h3,h4,h5,h6,h7⟩
  have hmp:0<m:=by dsimp [m];positivity
  have hscale:K^3≤m:=by rw [show m=K^A₀ from horder];exact Nat.pow_le_pow_right (by omega) (by omega)
  have hml:L≤m:=hKL.trans hscale
  have hm2:2≤m:=by omega
  have hn:2*(k+4)+1≤2*L:=by dsimp [k];omega
  have hfreq:2*(k+4)≤m^2+1:=by nlinarith only [hn,hml,Nat.mul_le_mul hm2 (show m≤m by rfl)]
  let C:=(Fintype.card ι:ℝ)*(D^2*(2*VisitGaussianClockInterpolate.Kprice Λ 192 A (k+3)+VisitGaussianClockInterpolate.Kprice Λ 192 A (k+4)))
  have hCap:C/4≤((2:ℝ)^L)⁻¹^B:=by
    have e:=VisitGaussianFitPrecision.finite_price (d:=Fintype.card ι) (Λ:=Λ) (A:=A) (m:=m) (k:=k) (B:=B) hmp (by omega:3≤L) (by dsimp [k];omega) hdim (by positivity)
      (by simpa only [m,horder] using h5) (by simpa only [m,horder] using h6) (by simpa only [m,horder] using h7)
    change ((Fintype.card ι:ℝ)/4)*D^2*(2*VisitGaussianClockInterpolate.Kprice Λ 192 A (k+3)+VisitGaussianClockInterpolate.Kprice Λ 192 A (k+4))≤_ at e
    dsimp only [C];linarith only [e]
  have cert:=VisitGaussianActualSpareRead.actual hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall x (2*L) δ ha1 grade hsm Y Q hY hQ L k p (m^2+1) hpGrid (le_refl _) hfreq Λ h1 h2 hn (le_refl _) (by push_cast;exact h3) (by push_cast;exact h4)
  obtain ⟨S,φ,hφ,hS,Ψ,h₀,hΨ⟩:=cert
  refine ⟨S,φ,hφ,hS,Ψ,h₀,fun u hu=>⟨(hΨ u hu).1,(hΨ u hu).2.1,?_⟩⟩
  intro R ε₀
  have P:=(hΨ u hu).2.2
  have PP:(∫z,‖R u z-interpolate (m^2) (fun t=>R t z) u‖^2 ∂γ₂ ι)≤C:=by
    simpa only [Nat.add_sub_cancel] using P.1
  refine ⟨by change _≤4*((2:ℝ)^L)⁻¹^B;linarith only [hCap,PP],?_⟩
  intro T hT
  have hh: (∫z,‖(∑j,((1/2:ℝ)*gRate p u j) • T j z)-(1/2:ℝ) • R u z‖^2 ∂γ₂ ι)≤(1/4)*C:=by
    simpa only [Nat.add_sub_cancel] using P.2 T hT
  exact hh.trans (by linarith only [hCap])
end
end ColdStartV13.VisitGaussianScheduledSpareRead
#print axioms ColdStartV13.VisitGaussianScheduledSpareRead.actual

