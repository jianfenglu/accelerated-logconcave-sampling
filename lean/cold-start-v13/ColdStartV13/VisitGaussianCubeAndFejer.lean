import ColdStartV13.VisitInitialLieForce
import ColdStartV13.VisitGaussianPrecisionInitialBundle
import ColdStartV13.V13SignedAngularJointSeeds
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
namespace ColdStartV13.VisitGaussianLeastSquaresEnvelope
open ColdStartV13.VisitGaussianSliceEnvelope ColdStartV13.QuadratureFitTransfer ColdStartV13.Quadrature
open Set Filter Finset MeasureTheory
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureFitTransfer
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.QuadratureTail
noncomputable section
variable {Ω:Type} [MeasurableSpace Ω]

def leastError (primitive:Bool) (n M:ℕ) (f:ℝ→ℝ) (v:ℝ):ℝ:=
  let P:=fitFunction n M (fun i=>f (node (order n) i))
  if primitive then (∫t in (0:ℝ)..v,f t)-(∫t in (0:ℝ)..v,P t) else f v-P v

theorem fit (μ:Measure Ω) [SFinite μ] (J:ℕ→ℝ→Ω→ℝ)
    (k n M:ℕ) (hM:2≤M) (horder:order n=M^2) (hfreq:2*(k+4)≤M)
    (hc:∀n z,ContinuousOn (fun t=>J n t z) unit)
    (hd:∀n t,t∈unit→∀ z,HasDerivAt (fun v=>J n v z) (J (n+1) t z) t)
    (hFG:AEStronglyMeasurable (fun y:ℝ×Ω=>(J (k+4) y.1 y.2)^2+(J (k+4+1) y.1 y.2)^2) (unitLaw.prod μ))
    (A B:ℝ) (hf:∀t∈unit,MemLp (J (k+4) t) 2 μ ∧ (∫z,(J (k+4) t z)^2 ∂μ)≤A)
    (hg:∀t∈unit,MemLp (J (k+4+1) t) 2 μ ∧ (∫z,(J (k+4+1) t z)^2 ∂μ)≤B)
    (prim:Bool) {x:ℝ} (hx:x∈unit)
    (hm:AEStronglyMeasurable (fun z=>leastError prim n M (fun t=>J 0 t z) x) μ):
    let D:=fun z=>leastError prim n M (fun t=>J 0 t z) x
    let C:=(1+8*(M:ℝ)^2)*(2/((M-1:ℕ):ℝ)^(k+1))
    MemLp D 2 μ ∧ (∫ z,(D z)^2 ∂μ)≤C^2*(2*A+B):=by
  intro D C
  let Z:=cap (J (k+4)) (J (k+4+1))
  have HC:0≤C:=by unfold C;positivity
  have hZ(z:Ω):0≤Z z:=cap_nonneg _ _ z
  have H:=energy μ (J (k+4)) (J (k+4+1)) hFG A B hf hg
  have he(z:Ω):(D z)^2≤C^2*Z z:=by
    let K:=Real.sqrt (Z z)
    have cert:SliceCertificate k (fun t=>J 0 t z) K:=by
      refine ⟨fun n t=>J n t z,rfl,fun n _=>hc n z,fun n _ t ht=>hd n t ht z,?_⟩
      intro t ht
      rw [Real.norm_eq_abs]
      apply Real.le_sqrt_of_sq_le
      simpa only [sq_abs,Z,cap] using pathwise (fun t=>J (k+4) t z) (fun t=>J (k+4+1) t z)
        (hc _ z) (hc _ z) (fun y hy=>hd _ y ⟨hy.1.le,hy.2.le⟩ z) ht
    have h:|D z|≤C*K:=by
      cases prim with
      | false=>
        have e:=(fit_rates_from_derivatives hM horder hfreq (Real.sqrt_nonneg _) cert hx).1
        exact e.trans_eq (by unfold C baseError;ring)
      | true=>
        have e:=fit_primitive_error hM horder hfreq (Real.sqrt_nonneg _) cert hx
        have hp':0≤(1+8*(M:ℝ)^2)*baseError M k K:=by unfold baseError;dsimp [K];positivity
        exact (e.trans (mul_le_of_le_one_left hp' hx.2)).trans_eq (by unfold C baseError;ring)
    calc (D z)^2=|D z|^2:=(sq_abs _).symm
         _≤(C*K)^2:=(sq_le_sq₀ (abs_nonneg _) (mul_nonneg HC (Real.sqrt_nonneg _))).2 h
         _=C^2*Z z:=by rw [mul_pow,Real.sq_sqrt (hZ z)]
  have hInt:Integrable (fun z=>(D z)^2) μ:=by
    apply (H.1.const_mul (C^2)).mono' (hm.pow 2)
    apply ae_of_all;intro z
    change ‖(D z)^2‖≤C^2*Z z
    rw [Real.norm_of_nonneg (sq_nonneg _)];exact he z
  refine ⟨(memLp_two_iff_integrable_sq hm).2 hInt,?_⟩
  have hI:=integral_mono hInt (H.1.const_mul (C^2)) he
  rw [integral_const_mul] at hI
  exact hI.trans (mul_le_mul_of_nonneg_left H.2 (sq_nonneg _))
end
end ColdStartV13.VisitGaussianLeastSquaresEnvelope
#print axioms ColdStartV13.VisitGaussianLeastSquaresEnvelope.fit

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
open ColdStartV13.GainPath ColdStartV13.SignedAngularOrderedLift ColdStartV13.VisitShift ColdStartV13.GainFlow
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
namespace ColdStartV13.VisitGaussianOrderedCubeTable
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)

omit [DecidableEq ι] in
theorem solve {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsm:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1):
    ∃Y Q:X→Path,(∀p,Y p=affine r t θ p+orderedOp r t θ (Q p)) ∧
      ∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u):=by
  let b:NNReal:=⟨a,ha.le⟩
  let F:=scaledPotential U a
  have hF:ContDiff ℝ 1 F:=hU.comp (show ContDiff ℝ 1 (fun v:E=>Real.sqrt a • v) by fun_prop)
  have hL:LipschitzWith b (gradient F):=lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip b
  have hInt:=scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have he(q:ℝ)(hq:0<q)(y:E):meanForce (gibbs F) F q y=posteriorForce F q y:=meanForce_eq_gradient_smoothed hF hL hInt hq y
  have hG:ContDiffOn ℝ 1 (Function.uncurry (posteriorForce F)) (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
    (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1).congr (fun y hy=>(he _ hy.1 y.2).symm)
  have hforce(q)(hq:0<q)(hqr:q≤r):LipschitzWith b (posteriorForce F q):=by
    rw [←funext (he q hq)];exact actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  obtain ⟨Y,Q,_,heq⟩:=SignedAngularJointSeeds.actual_joint_paths (F:=F) (a:=b) (t:=t) (ψ:=2*θ) 1 (by decide) hr hr1 hsm hG hforce
  have hθ:signedAngle (2*θ) 0=θ:=by unfold signedAngle;ring
  have hd':t^2+(signedAngle (2*θ) 0)^2<1:=by rw [hθ];exact hd
  refine ⟨fun p=>Y (0,p),fun p=>Q (0,p),fun p=>?_,fun p u=>?_⟩
  · simpa only [SignedAngularMarks.kernel,hθ] using (heq (0,p) hd').1
  · simpa only [hθ] using (heq (0,p) hd').2 u

omit [DecidableEq ι] in
theorem zero {U:E→ℝ} {κ a r:ℝ} (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (x w g:E) (Y Q:Path)
    (hY:Y=affine r 0 0 (packed x w g)+orderedOp r 0 0 Q)
    (hQ:∀u,Q u=posteriorForce (scaledPotential U a) (width r 0 0 u) (Y u)):
    Q ⟨1,by norm_num⟩=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) r (r • x):=by
  let e:UnitInterval:=⟨1,by norm_num⟩
  have hQ':=ColdStartV13.VisitGaussianScalarEndpoints.force_actual hk ha hr hr1 hU hsc hLip x₀ hmode (show (0:ℝ)^2+0^2<1 by norm_num) Y Q hQ
  have hg:((0:ℝ),(0:ℝ))=(orderedGain 0 0 false e,orderedGain 0 0 true e):=by simp [orderedGain]
  have hh:=pairForce_obs r 0 0 x w g _ Y Q hY hQ' e hg
  simpa only [pairForce,radius,zero_pow (by decide:2≠0),add_zero,sub_zero,Real.sqrt_one,mul_one,zero_smul,smul_zero] using hh.symm

def table {p:ℕ} (Q:Cube p→X→Path) (r:ℝ) (x:E) (Ψ:ℝ→(E×E)→E×E) (j:Cube p)(z:E×E):E:=
  let z':=Ψ (node ((2^p)^2) j.1) z
  Q j (packed (r⁻¹ • x) z'.1 z'.2) ⟨1,by norm_num⟩

omit [DecidableEq ι] in
theorem ends {U:E→ℝ} {κ a r R L:ℝ} {p:ℕ} (hp:1≤p)
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hs:0≤endpoint R) (hd:(endpoint R)^2<1)
    (x:E) (Y Q:Cube p→X→Path)
    (hY:∀j y,Y j y=affine r (tAt p R j) (θAt p R L j) y+orderedOp r (tAt p R j) (θAt p R L j) (Q j y))
    (hQ:∀j y u,Q j y u=posteriorForce (scaledPotential U a) (width r (tAt p R j) (θAt p R L j) u) (Y j y u))
    (S:(E×E)→ℝ→E) (φ:E≃E) (hφ:∀w,φ w=S (x,w) (endpoint R))
    (hS:∀y,S y 0=y.2 ∧ ∀v∈Icc 0 (endpoint R),HasDerivWithinAt (S y)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r y.1 v (S y v)) (Icc 0 (endpoint R)) v)
    (Ψ:ℝ→(E×E)→E×E) (i:Clock p) (z:E×E):
    table Q r x Ψ (startIndex i) z-table Q r x Ψ (outIndex i) z=
      (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) r x)-
      axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r x (endpoint R) (φ (Ψ (node ((2^p)^2) i) z).1):=by
  let y:=r⁻¹ • x
  have hyr:r • y=x:=by simp [y,smul_smul,hr.ne']
  let z':=Ψ (node ((2^p)^2) i) z
  let b:=packed y z'.1 z'.2
  have hz:tAt p R (startIndex i)=0:=by change time p R (node _ 0)=0;simp [node,angle,time_zero]
  have hθ:θAt p R L (startIndex i)=0:=by
    change tilt R L (node (2^p) (2^p/2))=0
    rw [mid_node hp,tilt,sub_self,mul_zero]
  have h0Y:=hY (startIndex i) b
  have h0Q:=hQ (startIndex i) b
  simp only [hz,hθ] at h0Y h0Q
  have hz0:=zero hk ha hr hr1 hU hsc hLip x₀ hmode y z'.1 z'.2 _ _ h0Y h0Q
  obtain ⟨h1t,h1θ⟩:=out_coords hp i R L
  have h1Y:=hY (outIndex i) b
  have h1Q:=hQ (outIndex i) b
  simp only [h1t,h1θ] at h1Y h1Q
  have hss:=hS (r • y,z'.1)
  have hz1:=VisitGaussianScalarEndpoints.horizontal hk ha hr hr1 hU hsc hLip x₀ hmode hs hd y z'.1 z'.2 _ _ h1Y h1Q (S (r • y,z'.1)) hss.1 hss.2
  rw [hyr] at hz0 hz1
  change Q (startIndex i) b ⟨1,by norm_num⟩-Q (outIndex i) b ⟨1,by norm_num⟩=_
  rw [hz0,hz1,hφ]
theorem scheduled {U:E→ℝ} {κ a r R:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hR:0<R) (hR1:R≤1/2) (hs:0<VisitShift.endpoint R) (hs1:VisitShift.endpoint R<1) (hSmall:a*(r*VisitShift.endpoint R)^2≤1/8)
    (x:E) (δ:ℝ) (ha1:a≤1) (grade:|δ| *a*r≤(Real.sqrt (1-(VisitShift.endpoint R)^2)/2)^2)
    (hsm:a*3≤1/8)
    (K A₀ L p B:ℕ) (hK:2≤K) (hA:128≤A₀) (hB:B+3≤A₀) (hL:12≤L) (hKL:L≤K^3)
    (horder:2^p=K^A₀) (hpGrid:1≤p) (hdim:(Fintype.card ι:ℝ)≤(2:ℝ)^L):
    let s:=VisitShift.endpoint R
    let F:=scaledPotential U a
    let μ:=gibbs F
    ∃ Y Q:Cube p→X→Path,
      (∀j y,Y j y=affine r (tAt p R j) (θAt p R L j) y+orderedOp r (tAt p R j) (θAt p R L j) (Q j y)) ∧
      (∀j y u,Q j y u=posteriorForce F (width r (tAt p R j) (θAt p R L j) u) (Y j y u)) ∧
      ∃ S:(E×E)→ℝ→E, ∃ φ:E≃E,
      (∀w,φ w=S (x,w) s) ∧ (∀ y,S y 0=y.2 ∧ ∀ v∈Icc 0 s,HasDerivWithinAt (S y)
        (-r • axisForce μ F r y.1 v (S y v)) (Icc 0 s) v) ∧
      let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) s) x))
      let V:=fun y:E×E=>δ • (M y.1 y.2,meanForce μ F r x-axisForce μ F r x s (φ y.1))
      ∃ Ψ:ℝ→(E×E)→E×E,(∀ z,Ψ 0 z=z) ∧
        ∀u∈Icc (0:ℝ) 1,MeasurePreserving (Ψ u) (γ₂ ι) (γ₂ ι) ∧ (∀ z,HasDerivAt (fun t=>Ψ t z) (V (Ψ u z)) u) ∧
        let G:=fun v (z:E×E)=>meanForce μ F r x-axisForce μ F r x s (φ (Ψ v z).1)
        let ε₀:=((2:ℝ)^L)⁻¹
        (∫z,‖G u z-interpolate ((2^p)^2) (fun t=>G t z) u‖^2 ∂γ₂ ι)≤4*ε₀^B ∧
        (∫z,‖(∑j,((1/2:ℝ)*gRate p u j) • table Q r x Ψ j z)-(1/2:ℝ) • G u z‖^2 ∂γ₂ ι)≤ε₀^B:=by
  intro s F μ
  have hL2:(2:ℝ)≤(L:ℝ):=by exact_mod_cast (show 2≤L by omega)
  have hd(j:Cube p):(tAt p R j)^2+(θAt p R L j)^2<1:=by
    have h:=(geometry hR hR1 hL2 j).radial_bounds
    have hh:0<radial (tAt p R j) (θAt p R L j):=lt_of_lt_of_le (by positivity:0<R/2) h.2.2.1
    nlinarith only [h.1,sq_pos_of_pos hh]
  choose Y Q hY hQ using (fun j=>solve hk ha hr hr1 hsm hU hsc hLip x₀ hmode (hd j))
  let j₀:=outIndex (0:Clock p)
  have out:=out_coords hpGrid (0:Clock p) R L
  have HY:=hY j₀
  have HQ:=hQ j₀
  simp only [j₀,out.1,out.2] at HY HQ
  obtain ⟨S,φ,hφ,hS,Ψ,h₀,hΨ⟩:=VisitGaussianScheduledSpareRead.actual hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall x δ ha1 grade hsm _ _ HY HQ K A₀ L p B hK hA hB hL hKL horder hpGrid hdim
  refine ⟨Y,Q,hY,hQ,S,φ,hφ,hS,Ψ,h₀,fun u hu=>⟨(hΨ u hu).1,(hΨ u hu).2.1,?_⟩⟩
  intro G ε₀
  have hss:(VisitShift.endpoint R)^2<1:=by nlinarith only [mul_pos (sub_pos.mpr hs1) (show 0<1+VisitShift.endpoint R by linarith)]
  refine ⟨(hΨ u hu).2.2.1,(hΨ u hu).2.2.2 (table Q r x Ψ) (fun i z=>?_)⟩
  exact ends hpGrid hk ha hr hr1 hU hsc hLip x₀ hmode hs.le hss x Y Q hY hQ S φ hφ hS Ψ i z

end
end ColdStartV13.VisitGaussianOrderedCubeTable
#print axioms ColdStartV13.VisitGaussianOrderedCubeTable.solve
#print axioms ColdStartV13.VisitGaussianOrderedCubeTable.ends
#print axioms ColdStartV13.VisitGaussianOrderedCubeTable.scheduled

open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit ColdStartV13.QuadratureFitTransfer ColdStartV13.QuadratureError
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitGaussianInitialMismatch ColdStartV13.VisitGaussianInitialScalarReduction
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.GainFieldLipschitz ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
open private ColdStartV13.QuadratureFitTransfer.deltaGrid from ColdStartV13.QuadratureFitTransfer
namespace ColdStartV13.VisitGaussianInitialNativeFejer
noncomputable section
variable {p:ℕ} {q L:ℝ}
def index (p:ℕ) (hp:1≤p):Clock p≃Grid (gridN p):=finCongr (by rw [order_gridN p hp])
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
theorem rate_read (hp:1≤p) (H:Clock p→E) (t:ℝ):
    ∑j,rate p t j • H j= -(fitFunction (gridN p) (2^p) (H ∘ (index p hp).symm) (2*t)):=by
  let e:=index p hp
  rw [←e.symm.sum_comp (fun j=>rate p t j • H j),fitFunction,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have hi:(e.symm i).val<order (gridN p)+1:=i.isLt
  rw [rate,dite_eq_left hi,neg_smul]
  rfl

theorem primitive_read (hp:1≤p) (H:Clock p→E) (v:ℝ):
    ∑j,initialWeight p v j • H j= (-1/2:ℝ) • (∫t in (0:ℝ)..v,fitFunction (gridN p) (2^p) (H ∘ (index p hp).symm) t):=by
  let e:=index p hp
  rw [←e.symm.sum_comp (fun j=>initialWeight p v j • H j)]
  unfold fitFunction
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_smul_const,Finset.smul_sum,smul_smul]
    apply sum_congr rfl
    intro i _
    have hi:(e.symm i).val<order (gridN p)+1:=i.isLt
    rw [initialWeight,dite_eq_left hi,show -(1/2:ℝ)=(-1/2:ℝ) by ring];rfl
  · intro i _;exact ((Polynomial.continuous _).smul continuous_const).intervalIntegrable _ _

end
section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
/-- Native B and dB stencils are the actual weighted Fejér primitive
and value, respectively, not the interpolation formula for the local cube. -/
theorem errors (F:Frame p q L E) (hp:1≤p) (Y:Clock p→E→E) (z:E) (v:ℝ)
    (f:ℝ→E) (S dS:E)
    (hQ:∀i,forceRef F Y ((index p hp).symm i) z=f (node (order (gridN p)) i))
    (hS:S=z-(1/2:ℝ) • (∫t in (0:ℝ)..v,f t)) (hD:dS= -f v):
    let P:=fitFunction (gridN p) (2^p) (fun i=>f (node (order (gridN p)) i))
    readError F Y (v/2) false (fun _=>S) z=(1/2:ℝ) • ((∫t in (0:ℝ)..v,f t)-(∫t in (0:ℝ)..v,P t)) ∧
    readError F Y (v/2) true (fun _=>dS) z=f v-P v:=by
  intro P
  have hq:(fun j=>forceRef F Y j z) ∘ (index p hp).symm=(fun i:Grid (gridN p)=>f (node (order (gridN p)) i)):=funext hQ
  have hv:2*(v/2)=v:=by ring
  constructor
  · change (z+∑j,initialWeight p (2*(v/2)) j • forceRef F Y j z)-S=_
    rw [hv,primitive_read hp (fun j=>forceRef F Y j z),hq,hS]
    change (z+(-1/2:ℝ) • (∫t in (0:ℝ)..v,P t))-(z-(1/2:ℝ) • (∫t in (0:ℝ)..v,f t))=_
    module
  · change (0+∑j,rate p (v/2) j • forceRef F Y j z)-dS=_
    rw [rate_read hp (fun j=>forceRef F Y j z),hq,hv,hD,zero_add]
    change -P v-(-f v)=_;abel
end
end
end ColdStartV13.VisitGaussianInitialNativeFejer
#print axioms ColdStartV13.VisitGaussianInitialNativeFejer.errors
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit ColdStartV13.QuadratureFitTransfer ColdStartV13.QuadratureError
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitGaussianInitialMismatch ColdStartV13.VisitGaussianInitialScalarReduction
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.GainFieldLipschitz ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
open private ColdStartV13.QuadratureFitTransfer.deltaGrid from ColdStartV13.QuadratureFitTransfer
open ColdStartV13.VisitGaussianInitialNativeFejer ColdStartV13.VisitInitialLieForce
namespace ColdStartV13.VisitGaussianInitialPhysicalFejer
noncomputable section
variable {p:ℕ} {q L:ℝ}
variable {ι:Type} [Fintype ι]
local notation "X"=>V ι

/-- Same real scalar S and all its true Gaussian force jets. Only a
definitional identification of the numerical frame's force oracle is
needed; no assumptions on quadrature residuals or nodal equality. -/
theorem actual {U:X→ℝ} {κ a:ℝ} (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:X) (hmode:∀x,U x₀≤U x) (x:X) (F:Frame p q L X) (hp:1≤p)
    (hforce:∀η,0<η→η≤1→F.force η=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) η):
    let f:=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
    ∃ A:ℝ→X→X, (∀v∈unit,Continuous (A v)) ∧ (∀z,A 0 z=z) ∧
      (∀v∈unit,∀z,HasDerivAt (fun w=>A w z) ((-1/2:ℝ) • raw f x (v,A v z)) v) ∧
      (∀n,ContinuousOn (fun y:ℝ×X=>jet f x n (y.1,A y.1 y.2)) (unit ×ˢ univ)) ∧
      (∀n v,v∈unit→∀z,HasDerivAt (fun w=>jet f x n (w,A w z)) (jet f x (n+1) (v,A v z)) v) ∧
      let S:=fun (t:ℝ) z=>A (2*t) z
      let Y:=trueCenter p x S
      ∀v∈unit,∀z,
        let J:=fun w=>jet f x 0 (w,A w z)
        let P:=fitFunction (gridN p) (2^p) (fun i=>J (node (order (gridN p)) i))
        readError F Y (v/2) false (S (v/2)) z=(1/2:ℝ) • ((∫t in (0:ℝ)..v,J t)-(∫t in (0:ℝ)..v,P t)) ∧
        readError F Y (v/2) true (fun y=>deriv (fun t=>S t y) (v/2)) z=J v-P v:=by
  intro f
  obtain ⟨A,hc,h₀,hd,hjet,hJ,hInt,_⟩:=actual_force_jet_tower_continuous_seeds hk ha hU hsc hLip x₀ hmode x
  refine ⟨A,hc,h₀,hd,hjet,hJ,?_⟩
  intro S Y v hv z J P
  have hv2:2*(v/2)=v:=by ring
  have hval:S (v/2) z=z-(1/2:ℝ) • (∫t in (0:ℝ)..v,J t):=by
    change A (2*(v/2)) z=_
    rw [hv2]
    by_cases hz:v=0
    · subst v;simp [h₀]
    let t:=v/2
    have ht:t≠0:=div_ne_zero hz (by norm_num)
    have h:=add_left_cancel (hInt v hv z)
    have b:=congrArg (fun w:X=>t⁻¹ • w) h
    change t⁻¹ • (t • (z-(1/2:ℝ) • (∫w in (0:ℝ)..v,J w)))=t⁻¹ • (t • (A v z)) at b
    simpa only [smul_smul,inv_mul_cancel₀ ht,one_smul] using b.symm
  have hfast:HasDerivAt (fun t:ℝ=>2*t) 2 (v/2):=by simpa using (hasDerivAt_id (v/2)).const_mul (2:ℝ)
  have hz':HasDerivAt (fun t=>A (2*t) z) ((2:ℝ) • ((-1/2:ℝ) • J v)) (v/2):=by
    have htime:2*(v/2)∈unit:=by rwa [hv2]
    have H:=(hd (2*(v/2)) htime z).scomp (v/2) hfast
    change HasDerivAt (fun t:ℝ=>A (2*t) z) ((2:ℝ) • ((-1/2:ℝ) • raw f x (2*(v/2),A (2*(v/2)) z))) (v/2) at H
    rw [hv2] at H;exact H
  have hvel:deriv (fun t=>S t z) (v/2)= -J v:=by
    rw [show (fun t=>S t z)=(fun t=>A (2*t) z) by rfl,hz'.deriv]
    module
  have hQ(i:Grid (gridN p)):forceRef F Y ((index p hp).symm i) z=J (node (order (gridN p)) i):=by
    let j:Clock p:=(index p hp).symm i
    let w:=node ((2^p)^2) j
    have hn:node (order (gridN p)) i=w:=by exact congrArg (fun n:ℕ=>node n i.val) (order_gridN p hp)
    rw [hn]
    change F.force (rootRadius p j) (x+(w/2) • A (2*(w/2)) z)=raw f x (w,A w z)
    rw [hforce _ (rootRadius_bounds p j).1 (rootRadius_bounds p j).2,show 2*(w/2)=w by ring];rfl
  exact errors F hp Y z v J _ _ hQ hval hvel
end
end ColdStartV13.VisitGaussianInitialPhysicalFejer
#print axioms ColdStartV13.VisitGaussianInitialPhysicalFejer.actual

