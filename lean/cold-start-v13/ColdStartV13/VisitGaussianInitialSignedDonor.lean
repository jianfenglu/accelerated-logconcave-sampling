import ColdStartV13.VisitGaussianInitialSolved
import ColdStartV13.ScheduledComparisonLaw
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import ColdStartV13.V13SignedAngularJointSeeds
import ColdStartV13.VisitGaussianPureRead
open Set Filter Finset MeasureTheory ProbabilityTheory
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
open ColdStartV13.GainPath ColdStartV13.SignedAngularOrderedLift ColdStartV13.VisitShift ColdStartV13.GainFlow
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
open ColdStartV13.VisitInitialLieForce ColdStartV13.QuadratureError ColdStartV13.QuadratureTail
open private ColdStartV13.VisitInitialLieForce.jet_smooth ColdStartV13.VisitInitialLieForce.raw_smooth from ColdStartV13.VisitInitialLieForce
namespace ColdStartV13.VisitGaussianInitialSignedDonor
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)


/- Match the original signed zero-horizontal two-noise source to the
same marked initial scalar force at every clock parameter v. -/
omit [DecidableEq ι] in
theorem value {U:E→ℝ} {κ a:ℝ} (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (x w g:E) (v:ℝ) (hv:v∈unit)
    (A:ℝ→E→E) (h0:∀z,A 0 z=z)
    (hA:∀t∈unit,∀z,HasDerivAt (fun b=>A b z) ((-1/2:ℝ) • raw
      (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) x (t,A t z)) t)
    (Y Q:Path) (hY:Y=affine 1 0 (v/2) (packed x w g)+orderedOp 1 0 (v/2) Q)
    (hQ:∀u,Q u=posteriorForce (scaledPotential U a) (width 1 0 (v/2) u) (Y u)):
    Q ⟨1,by norm_num⟩=jet (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) x 0 (v,A v g):=by
  let f:=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
  let S:=fun t=>A (2*t) g
  have he:∀t,axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) 1 ((1:ℝ) • x) t (S t)=raw f x (2*t,S t):=by
    intro t
    simp [axisForce,raw,f,show 2*t/2=t by ring]
  have hs:∀t∈Icc (0:ℝ) (v/2),HasDerivWithinAt S ((-1:ℝ) • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) 1 ((1:ℝ) • x) t (S t)) (Icc 0 (v/2)) t:=by
    intro t ht
    have h2:2*t∈unit:=⟨by linarith only [ht.1],by linarith only [ht.2,hv.2]⟩
    have hfast:HasDerivAt (fun t:ℝ=>2*t) 2 t:=by simpa using (hasDerivAt_id t).const_mul (2:ℝ)
    have H:=(hA (2*t) h2 g).scomp t hfast
    change HasDerivAt S ((2:ℝ) • ((-1/2:ℝ) • raw f x (2*t,S t))) t at H
    rw [he];convert H.hasDerivWithinAt using 1;module
  have hD:(v/2)^2<1:=by nlinarith only [mul_nonneg hv.1 (sub_nonneg.mpr hv.2),hv.1,hv.2]
  have h:=VisitGaussianVerticalEndpoint.vertical hk ha (by norm_num:0<(1:ℝ)) (by norm_num) hU hsc hLip x₀ hmode
    (by linarith only [hv.1]:0≤v/2) hD x w g Y Q hY hQ S (by simp [S,h0]) hs
  rw [he] at h
  simpa only [S,show 2*(v/2)=v by ring,jet] using h

omit [DecidableEq ι] in
theorem tower (G:ℝ→E) (J:ℕ→ℝ→E) (hz:∀x∈unit,G x=J 0 x)
    (hd:∀n x,x∈unit→HasDerivAt (J n) (J (n+1) x) x) (n:ℕ):
    ∀x∈unit,iteratedDerivWithin n G unit x=J n x:=by
  induction n with
  | zero=>simpa using hz
  | succ n ih=>
    intro x hx;rw [iteratedDerivWithin_succ,derivWithin_congr ih (ih x hx)]
    exact (hd n x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num: (0:ℝ)<1) x hx)

omit [DecidableEq ι] in
theorem shift (G:ℝ→E) (J:ℕ→ℝ→E) (v:ℝ) (hv:v∈unit) (n:ℕ)
    (hG:ContDiffAt ℝ n G (1/2-v)) (he:∀t∈unit,G (1/2-t)=J 0 t)
    (hd:∀m t,t∈unit→HasDerivAt (J m) (J (m+1) t) t):
    J n v=((-1:ℝ)^n) • iteratedDeriv n G (1/2-v):=by
  have hreg:ContDiffAt ℝ n (fun t=>G (1/2-t)) v:=hG.comp v (contDiffAt_const.sub contDiffAt_id)
  have H:=tower (fun t=>G (1/2-t)) J he hd n v hv
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num:(0:ℝ)<1)) hreg hv] at H
  exact H.symm.trans (congrFun (iteratedDeriv_comp_const_sub n G (1/2)) v)

omit [DecidableEq ι] in
theorem cut_price (g:E→ℝ) (Q:E×E→ℝ) (n:ℕ) (B:ℝ)
    (hQ:MemLp Q 2 ((stdGaussian E).prod (stdGaussian E)))
    (hB:(∫z,(Q z)^2 ∂((stdGaussian E).prod (stdGaussian E)))≤B)
    (he:∀z:E×E,g z.2=(-1:ℝ)^n*Q z):
    MemLp g 2 (stdGaussian E) ∧ (∫z,(g z)^2 ∂stdGaussian E)≤B:=by
  let γ:=stdGaussian E
  have hpow:((-1:ℝ)^n)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have hs:MemLp (fun z:E×E=>g z.2) 2 (γ.prod γ):=by
    have e:(fun z:E×E=>g z.2)=(fun z=>(-1:ℝ)^n*Q z):=funext he
    rw [e];exact hQ.const_mul _
  have hm:AEStronglyMeasurable g γ:=hs.aestronglyMeasurable.prodMk_left.exists.choose_spec
  have hmp:MeasurePreserving Prod.snd (γ.prod γ) γ:=measurePreserving_snd
  have hs':eLpNorm (fun z:E×E=>g z.2) 2 (γ.prod γ)=eLpNorm g 2 γ:=eLpNorm_comp_measurePreserving hm hmp
  refine ⟨(memLp_iff.2 (hs' ▸ hs.eLpNorm_lt_top)),?_⟩
  have e:(fun z:E×E=>(g z.2)^2)=(fun z=>(Q z)^2):=by funext z;rw [he,mul_pow,hpow,one_mul]
  have hI:=integral_fun_snd (μ:=γ) (ν:=γ) (fun z=>(g z)^2)
  rw [e] at hI
  simpa [γ] using hI.symm.trans_le hB
omit [DecidableEq ι] in
theorem cost {U:E→ℝ} {κ a:ℝ} (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (x:E)
    (A:ℝ→E→E) (h0:∀z,A 0 z=z)
    (hA:∀t∈unit,∀z,HasDerivAt (fun b=>A b z) ((-1/2:ℝ) • raw
      (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) x (t,A t z)) t)
    (Y Q:ℝ×X→Path)
    (hEq:∀v∈unit,∀b:X,Y (1/2-v,b)=affine 1 0 (v/2) b+orderedOp 1 0 (v/2) (Q (1/2-v,b)) ∧
      ∀u,Q (1/2-v,b) u=posteriorForce (scaledPotential U a) (width 1 0 (v/2) u) (Y (1/2-v,b) u))
    (n:ℕ) (v:ℝ) (hv:v∈unit) (i:ι) (B:ℝ):
    let G:=fun (p:E×E) t=>Q (t,packed x p.1 p.2) ⟨1,by norm_num⟩
    let T:=fun p:E×E=>iteratedDeriv n (G p) (1/2-v) i
    (∀p,ContDiffAt ℝ n (G p) (1/2-v))→
    MemLp T 2 ((stdGaussian E).prod (stdGaussian E))→
    (∫z,(T z)^2 ∂((stdGaussian E).prod (stdGaussian E)))≤B→
      let f:=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
      let J:=fun g=>jet f x n (v,A v g) i
      MemLp J 2 (stdGaussian E) ∧ (∫z,(J z)^2 ∂stdGaussian E)≤B:=by
  intro G T hG hT hB f J
  have hM:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
    contDiffOn_infty.2 (fun j=>actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode j)
  let I:=Ioo (-2:ℝ) 2 ×ˢ (univ:Set E)
  have hI:IsOpen I:=isOpen_Ioo.prod isOpen_univ
  have hs:ContDiffOn ℝ ∞ (raw f x) I:=
    ColdStartV13.VisitInitialLieForce.raw_smooth x hM (fun p hp=>by
      nlinarith only [mul_pos (sub_pos.mpr hp.1.2) (sub_pos.mpr hp.1.1)])
  apply cut_price J T n B hT hB
  intro z
  let V:=fun m t=>jet f x m (t,A t z.2)
  have hj:∀m t,t∈unit→HasDerivAt (V m) (V (m+1) t) t:=by
    intro m t ht
    have hin:(t,A t z.2)∈I:=⟨⟨by linarith only [ht.1],by linarith only [ht.2]⟩,trivial⟩
    have h:=((ColdStartV13.VisitInitialLieForce.jet_smooth x hI hs m).contDiffAt (hI.mem_nhds hin)).differentiableAt (by simp)
    exact h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hA t ht z.2))
  have he(t)(ht:t∈unit):G z (1/2-t)=V 0 t:=by
    let b:=packed x z.1 z.2
    exact value hk ha hU hsc hLip x₀ hmode x z.1 z.2 t ht A h0 hA (Y (1/2-t,b)) (Q (1/2-t,b)) (hEq t ht b).1 (hEq t ht b).2
  have hh:=shift (G z) V v hv n (hG z) he hj
  exact congrArg (fun y:E=>y i) hh

omit [DecidableEq ι] in
theorem source {U:E→ℝ} {κ a:ℝ} (hk:1≤κ) (ha:0<a) (hsm:a*3≤1/8) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (n:ℕ) (hn:n≠0):
    ∃Y Q:ℝ×X→Path,(∀v∈unit,∀b:X,Y (1/2-v,b)=affine 1 0 (v/2) b+orderedOp 1 0 (v/2) (Q (1/2-v,b)) ∧
      ∀u,Q (1/2-v,b) u=posteriorForce (scaledPotential U a) (width 1 0 (v/2) u) (Y (1/2-v,b) u)) ∧
      ∀v∈unit,∀b:X,∀u:UnitInterval,ContDiffAt ℝ n (fun s=>Q (s,b) u) (1/2-v):=by
  let b:NNReal:=⟨a,ha.le⟩
  let F:=scaledPotential U a
  have hF:ContDiff ℝ 1 F:=hU.comp (show ContDiff ℝ 1 (fun v:E=>Real.sqrt a • v) by fun_prop)
  have hL:LipschitzWith b (gradient F):=lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip b
  have hInt:=scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have he(q:ℝ)(hq:0<q)(y:E):meanForce (gibbs F) F q y=posteriorForce F q y:=meanForce_eq_gradient_smoothed hF hL hInt hq y
  have hG:ContDiffOn ℝ n (Function.uncurry (posteriorForce F)) (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
    (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode n).congr (fun y hy=>(he _ hy.1 y.2).symm)
  have hforce(q)(hq:0<q)(hqr:q≤1):LipschitzWith b (posteriorForce F q):=by
    rw [←funext (he q hq)];exact actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq hqr
  obtain ⟨Y,Q,hreg,heq⟩:=SignedAngularJointSeeds.actual_joint_paths (F:=F) (a:=b) (r:=1) (t:=0) (ψ:=1/2) n hn (by norm_num) (by norm_num) hsm hG hforce
  have hθ(v:ℝ):signedAngle (1/2) (1/2-v)=v/2:=by unfold signedAngle;ring
  have hD(v)(hv:v∈unit):(0:ℝ)^2+(signedAngle (1/2) (1/2-v))^2<1:=by
    rw [hθ];nlinarith only [mul_nonneg hv.1 (sub_nonneg.mpr hv.2),hv.1,hv.2]
  refine ⟨Y,Q,?_,?_⟩
  · intro v hv w
    simpa only [hθ,SignedAngularMarks.kernel] using heq (1/2-v,w) (hD v hv)
  · intro v hv w u
    let ev:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ u
    have hP:ContDiffAt ℝ n (fun s:ℝ=>(s,w)) (1/2-v):=contDiffAt_id.prodMk contDiffAt_const
    have hQ:ContDiffAt ℝ n (fun s=>Q (s,w)) (1/2-v):=((hreg (1/2-v,w) (hD v hv)).2).comp (1/2-v) hP
    exact ev.contDiff.contDiffAt.comp (1/2-v) hQ

end
end ColdStartV13.VisitGaussianInitialSignedDonor
#print axioms ColdStartV13.VisitGaussianInitialSignedDonor.value
#print axioms ColdStartV13.VisitGaussianInitialSignedDonor.shift
#print axioms ColdStartV13.VisitGaussianInitialSignedDonor.cut_price
#print axioms ColdStartV13.VisitGaussianInitialSignedDonor.cost

#print axioms ColdStartV13.VisitGaussianInitialSignedDonor.source

open Set Finset MeasureTheory
open ColdStartV13.ComparisonTableBounds ColdStartV13.Precision ColdStartV13.VisitValidity ColdStartV13.VisitScales
open ColdStartV13.VisitInitialMarkedReadWeights ColdStartV13.ComparisonTableTree
namespace ColdStartV13.VisitGaussianInitialFejerPrecision
noncomputable section
theorem contraction {A K s:ℕ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hCut:A^2≤K):
    a A K*rowBound (s*A) (Precision.q A K)≤1/4:=by
  let p:=s*A
  let q:=Precision.q A K
  obtain ⟨_,hq,hQ,_⟩:=scheduled_row_inputs hA hK hdy hCut
  have hq':0<q:=hq
  have hQ':q≤1/2:=hQ
  have hcard:(Fintype.card (VisitGrid.Cube p):ℝ)≤8*(Precision.n A K:ℝ):=by
    have h:=card_cube_le p
    have hh:(2^p:ℕ)^4=Precision.n A K:=by unfold Precision.n p;rw [M₀_dyadic hdy]
    rw [hh] at h;exact_mod_cast h
  have hnq:(Precision.n A K:ℝ)≤q⁻¹:=by
    change (Precision.n A K:ℝ)≤(((Precision.n A K:ℝ)^K)⁻¹)⁻¹
    rw [inv_inv]
    have hh:(1:ℝ)≤Precision.n A K:=by
      change (1:ℝ)≤((M₀ A K)^4:ℕ)
      unfold M₀;push_cast;exact one_le_pow₀ (one_le_pow₀ (by exact_mod_cast (show 1≤K by omega)))
    simpa only [pow_one] using pow_le_pow_right₀ hh (show 1≤K by omega)
  calc _≤q^A*((8*q⁻¹)*(112/q^4)):=by
         change q^A*((Fintype.card (VisitGrid.Cube p):ℝ)*(112/q^4))≤_
         gcongr
         exact hcard.trans (mul_le_mul_of_nonneg_left hnq (by norm_num))
       _=896*q^(A-5):=by
         nth_rewrite 1 [show A=A-5+5 by omega];rw [pow_add];field_simp;ring
       _≤896*(1/2:ℝ)^12:=by
         apply mul_le_mul_of_nonneg_left _ (by norm_num)
         exact (pow_le_pow_of_le_one hq'.le (by linarith) (show 12≤A-5 by omega)).trans (pow_le_pow_left₀ hq'.le hQ' _)
       _≤1/4:=by norm_num

theorem amplification {D l R W:ℝ} (hD:0≤D) (hl:0≤l) (hw:W≤R) (hc:l*R≤1/4):
    D+W*(l*((D/4)/(1-l*R)))≤2*D:=by
  have hden:0<1-l*R:=by linarith
  have hwl:W*l≤1/4:=(mul_le_mul_of_nonneg_right hw hl).trans (by simpa only [mul_comm] using hc)
  have he:W*(l*((D/4)/(1-l*R)))=(W*l*D)/(4*(1-l*R)):=by field_simp
  rw [he]
  have hp:0<4*(1-l*R):=by positivity
  have hnum:W*l*D≤D*(4*(1-l*R)):=by
    calc _≤(1/4)*D:=mul_le_mul_of_nonneg_right hwl hD
         _≤D*(4*(1-l*R)):=by rw [mul_comm (1/4:ℝ)];gcongr;linarith
  linarith only [(div_le_iff₀ hp).2 hnum]

/- Finite precision on the actual Fejér (m, m²)-grid: b=m−1, k=j+2.
No independent root perturbation is assumed. -/
theorem finite {m j L B d:ℕ} (hm:2≤m) (hL:8≤L) (hdepth:L≤2*j)
    (hd:(d:ℝ)≤(2:ℝ)^L) {J C:ℝ} (hJ:0≤J) (hC:0≤C)
    (hjet:J≤((m-1:ℕ):ℝ)^(j+2)) (hscale:(2:ℝ)^(2*(B+3))≤((m-1:ℕ):ℝ))
    (hamp:C≤2*((1+8*(m:ℝ)^2)*(2/((m-1:ℕ):ℝ)^(j+3)))):
    C^2*((d:ℝ)*J)≤((2:ℝ)^L)⁻¹^B:=by
  let b:ℝ:=((m-1:ℕ):ℝ)
  have hb:1≤b:=by dsimp only [b];exact_mod_cast (show 1≤m-1 by omega)
  have hb':0<b:=zero_lt_one.trans_le hb
  have hm':(m:ℝ)≤2*b:=by
    have h:(2:ℝ)≤m:=by exact_mod_cast hm
    dsimp only [b];rw [Nat.cast_sub (by omega),Nat.cast_one];linarith
  have hpre:1+8*(m:ℝ)^2≤33*b^2:=by
    have h₂:((m:ℝ)^2)≤(2*b)^2:=pow_le_pow_left₀ (by positivity) hm' 2
    nlinarith only [h₂,one_le_pow₀ hb (n:=2)]
  have hc:C≤132/b^(j+1):=by
    apply hamp.trans
    change 2*((1+8*(m:ℝ)^2)*(2/b^(j+3)))≤_
    calc _≤2*((33*b^2)*(2/b^(j+3))):=by gcongr
         _=132/b^(j+1):=by rw [show j+3=(j+1)+2 by omega,pow_add];field_simp;ring
  have hbig:C^2*((d:ℝ)*J)≤17424*(d:ℝ)/b^j:=by
    calc _≤(132/b^(j+1))^2*((d:ℝ)*b^(j+2)):=mul_le_mul (pow_le_pow_left₀ hC hc 2) (mul_le_mul_of_nonneg_left hjet (by positivity)) (mul_nonneg (by positivity) hJ) (by positivity)
         _=17424*(d:ℝ)/b^j:=by rw [pow_add b j 1,pow_add b j 2,pow_one];field_simp;ring
  have hconst:17424≤((2:ℝ)^L)^2:=by
    have h8: (2:ℝ)^8≤(2:ℝ)^L:=pow_le_pow_right₀ (by norm_num) hL
    norm_num at h8;nlinarith only [h8,sq_nonneg ((2:ℝ)^L-256)]
  have hfund:((2:ℝ)^L)^(B+3)≤b^j:=by
    calc _=(2:ℝ)^(L*(B+3)):= (pow_mul _ _ _).symm
         _≤(2:ℝ)^((2*j)*(B+3)):=pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hdepth)
         _=((2:ℝ)^(2*(B+3)))^j:=by rw [←pow_mul];congr 1;ring
         _≤b^j:=pow_le_pow_left₀ (by positivity) hscale _
  apply hbig.trans
  rw [inv_pow,←one_div]
  apply (div_le_div_iff₀ (pow_pos hb' _) (by positivity)).2
  calc (17424*(d:ℝ))*((2:ℝ)^L)^B≤((((2:ℝ)^L)^2)*(2:ℝ)^L)*((2:ℝ)^L)^B:=by gcongr
       _=((2:ℝ)^L)^(B+3):=by rw [pow_add];ring
       _≤1*b^j:=by simpa using hfund
end
end ColdStartV13.VisitGaussianInitialFejerPrecision
#print axioms ColdStartV13.VisitGaussianInitialFejerPrecision.contraction
#print axioms ColdStartV13.VisitGaussianInitialFejerPrecision.amplification
#print axioms ColdStartV13.VisitGaussianInitialFejerPrecision.finite
namespace ColdStartV13.VisitGaussianInitialPhysicalPrecision
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.Precision ColdStartV13.VisitValidity ColdStartV13.VisitScales
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableBounds
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid ColdStartV13.QuadratureTensor
open ColdStartV13.VisitInitialLieForce ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitGaussianInitialMismatch ColdStartV13.VisitGaussianInitialSignedDonor
open ColdStartV13.GibbsCurvature ColdStartV13.GainFieldLipschitz ColdStartV13.ForceMixing
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path" => C(UnitInterval,E)

theorem native {A₀ K s B:ℕ} (hA:90≤A₀) (hPow:2*(B+3)+1≤A₀) (hK:16≤K)
    (hdy:K=2^s) (hCut:A₀^2≤K) (hDim:(d:ℝ)≤(2:ℝ)^(bits A₀ K s))
    {U:E→ℝ} {κ:ℝ} (hk:1≤κ) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (x:E):
    let a:=Precision.a A₀ K
    let L:=bits A₀ K s
    let p:=s*A₀
    let m:ℕ:=2^p
    let k:ℕ:=(L-7)+2
    let budget:ℝ:=((m-1:ℕ):ℝ)^k/3
    let F:=posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let f:=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
    ∃Y Q:ℝ×X→Path,(∀v∈unit,∀b:X,Y (1/2-v,b)=affine 1 0 (v/2) b+orderedOp 1 0 (v/2) (Q (1/2-v,b)) ∧
      ∀u,Q (1/2-v,b) u=posteriorForce (scaledPotential U a) (width 1 0 (v/2) u) (Y (1/2-v,b) u)) ∧
    ∃ A:ℝ→E→E,(∀z,A 0 z=z) ∧ (∀v∈unit,∀z,HasDerivAt (fun s=>A s z) ((-1/2:ℝ) • raw f x (v,A v z)) v) ∧
    ((∀n,n=k+4 ∨ n=k+5→∀i:Fin d,∀v∈unit,
      let T:=fun z:E×E=>iteratedDeriv n (fun t=>Q (t,packed x z.1 z.2) ⟨1,by norm_num⟩) (1/2-v) i
      MemLp T 2 ((stdGaussian E).prod (stdGaussian E)) ∧
      (∫z,(T z)^2 ∂((stdGaussian E).prod (stdGaussian E)))≤budget)→
    ∀v∈unit,∀b:Bool,
      let S:=fun (t:ℝ) z=>A (2*t) z
      let err:=fun z=>readout F (v/2) x b z-(if b then deriv (fun t=>S t z) (v/2) else S (v/2) z)
      MemLp err 2 (stdGaussian E) ∧ (∫z,‖err z‖^2 ∂stdGaussian E)≤(ε₀ A₀ K)^B):=by
  intro a L p m k budget F f
  have ha:0<a:=a_pos (by omega)
  obtain ⟨hp,hq,hQ,_⟩:=scheduled_row_inputs hA hK hdy hCut
  have hsm:a*3≤1/8:=by
    have e:a≤(1/2:ℝ)^5:=(pow_le_pow_of_le_one hq.le (by linarith only [hQ]) (show 5≤A₀ by omega)).trans (pow_le_pow_left₀ hq.le hQ _)
    norm_num at e;linarith
  have hL:14≤L:=by
    change 14≤K^2*(s*A₀)
    exact (by nlinarith :14≤K^2).trans (Nat.le_mul_of_pos_right _ hp)
  have hM:m=K^A₀:=(M₀_dyadic hdy).symm
  have hm:2≤m:=by rw [hM];exact (by omega:2≤K).trans (Nat.le_self_pow (by omega) _)
  have hScale:(2:ℝ)^(2*(B+3))≤((m-1:ℕ):ℝ):=by
    have he:(2:ℕ)^(2*(B+3)+1)≤m:=by rw [hM];exact (Nat.pow_le_pow_right (by decide) hPow).trans (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ] at he
    have hn:(0:ℕ)<2^(2*(B+3)):=by positivity
    have hpow:(2:ℕ)^(2*(B+3))≤m-1:=by omega
    exact_mod_cast hpow
  have hf:2*(k+4)≤m:=by
    have hLK:L≤K^3:=bits_le hK hdy hCut
    have hkL:k+4≤L:=by dsimp [k];omega
    rw [hM]
    calc _≤2*K^3:=Nat.mul_le_mul_left _ (hkL.trans hLK)
         _≤K^3*K:=by rw [mul_comm 2];gcongr;omega
         _=K^4:=by ring
         _≤_:=Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨Y,Q,hEq,hreg⟩:=source hk ha hsm hU hsc hLip x₀ hmode (k+5) (by omega)
  have hF:(∀η,F.force η=f η) ∧ (F.lip:ℝ)=a ∧ (F.rootBound:ℝ)=rowBound p (Precision.q A₀ K):=by
    unfold F posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    exact ⟨fun _=>rfl,rfl,rfl⟩
  obtain ⟨A,h₀,hD,hR⟩:=VisitGaussianRootSolved.price hk ha hU hsc hLip x₀ hmode x F hp (fun η _ _=>hF.1 η)
  refine ⟨Y,Q,hEq,A,h₀,hD,?_⟩
  intro htest v hv b S err
  have hcut(n:ℕ)(hn:n=k+4 ∨ n=k+5):∀i:Fin d,∀t∈unit,
      MemLp (fun z=>jet f x n (t,A t z) i) 2 (stdGaussian E) ∧
      (∫z,(jet f x n (t,A t z) i)^2 ∂stdGaussian E)≤budget:=by
    intro i t ht
    have hc: n≤k+5:=by rcases hn with h|h <;> omega
    exact cost hk ha hU hsc hLip x₀ hmode x A h₀ hD Y Q hEq n t ht i budget
      (fun z=>(hreg t ht (packed x z.1 z.2) ⟨1,by norm_num⟩).of_le (by exact_mod_cast hc))
      (htest n hn i t ht).1 (htest n hn i t ht).2
  obtain ⟨he1,he₂⟩:=hR k hf budget budget (hcut _ (Or.inl rfl)) (hcut _ (Or.inr (by omega))) v hv b
  refine ⟨he1,he₂.trans ?_⟩
  rw [Fintype.card_fin,ε₀_dyadic hK hdy]
  let D:=(1+8*(m:ℝ)^2)*(2/((m-1:ℕ):ℝ)^(k+1))
  have hD0:0≤D:=by dsimp [D];positivity
  let W:=∑j,|weights p (v/2) b j|
  have hW:W≤rowBound p (Precision.q A₀ K):=weights_row hp hq (by linarith) ⟨by linarith only [hv.1],by linarith only [hv.2]⟩ b
  have hc:=VisitGaussianInitialFejerPrecision.amplification hD0 ha.le hW (VisitGaussianInitialFejerPrecision.contraction hA hK hdy hCut)
  let H:=D+W*(a*((D/4)/(1-a*rowBound p (Precision.q A₀ K))))
  rw [hF.2.1,hF.2.2]
  change H^2*((d:ℝ)*(2*budget+budget))≤_
  have ht:0<1-a*rowBound p (Precision.q A₀ K):=by linarith only [VisitGaussianInitialFejerPrecision.contraction hA hK hdy hCut]
  have hH:0≤H:=by dsimp [H,W];positivity
  apply VisitGaussianInitialFejerPrecision.finite (j:=L-7) hm (by omega) (by omega) hDim (by dsimp [budget];positivity) hH _ hScale hc
  change 2*(((m-1:ℕ):ℝ)^k/3)+((m-1:ℕ):ℝ)^k/3≤_
  dsimp only [k];linarith
end
end ColdStartV13.VisitGaussianInitialPhysicalPrecision
#print axioms ColdStartV13.VisitGaussianInitialPhysicalPrecision.native

namespace ColdStartV13.VisitGaussianInitialFejerPrecision
noncomputable section
theorem absorb {K A m D c k:ℕ} (hK:3≤K) (hk:6≤k) (hM:m=K^A) (hA:2+2*c*D≤A)
    {H:ℝ} (hH:0≤H) (hbase:H≤(K:ℝ)^D):
    H^(c*(k+6))≤((m-1:ℕ):ℝ)^k/3:=by
  have hK1:(1:ℝ)≤K:=by exact_mod_cast (show 1≤K by omega)
  have hA1:0<A:=by omega
  have hcapN:K^(A-1)≤m-1:=by
    rw [hM]
    have he:K^A=K^(A-1)*K:=by rw [←pow_succ,show A-1+1=A by omega]
    have hpos:0<K^(A-1):=by positivity
    have hmul:K^(A-1)*2≤K^(A-1)*K:=Nat.mul_le_mul_left _ (by omega)
    rw [he];omega
  have hcap:(K:ℝ)^(A-1)≤((m-1:ℕ):ℝ):=by exact_mod_cast hcapN
  have hth:3≤(K:ℝ)^k:=by
    have h:(K:ℝ)^1≤(K:ℝ)^k:=pow_le_pow_right₀ hK1 (by omega)
    rw [pow_one] at h;exact (by exact_mod_cast hK: (3:ℝ)≤K).trans h
  have hd:D*(c*(k+6))≤(2*c*D)*k:=by
    have h:=Nat.mul_le_mul_left (D*c) (show k+6≤2*k by omega)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  apply (le_div_iff₀ (by norm_num)).2
  calc H^(c*(k+6))*3≤((K:ℝ)^D)^(c*(k+6))*((K:ℝ)^k):=mul_le_mul (pow_le_pow_left₀ hH hbase _) hth (by norm_num) (by positivity)
       _≤(K:ℝ)^((2*c*D)*k)*(K:ℝ)^k:=by rw [←pow_mul];gcongr
       _=((K:ℝ)^(2*c*D+1))^k:=by rw [←pow_add,←pow_mul];congr 1;ring
       _≤((m-1:ℕ):ℝ)^k:=pow_le_pow_left₀ (by positivity) ((pow_le_pow_right₀ hK1 (by omega : 2*c*D+1≤A-1)).trans hcap) _
end
end ColdStartV13.VisitGaussianInitialFejerPrecision
#print axioms ColdStartV13.VisitGaussianInitialFejerPrecision.absorb

