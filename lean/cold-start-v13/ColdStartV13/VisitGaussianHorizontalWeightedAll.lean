import ColdStartV13.VisitGaussianHorizontalJointChart
import ColdStartV13.VisitGaussianHorizontalPrefixBC
import ColdStartV13.VisitGaussianWeightedBFTC
import ColdStartV13.VisitGaussianHorizontalEnvelope
import ColdStartV13.VisitFreshQuantAngle

open Set
open scoped ContDiff NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.GainFieldLipschitz ColdStartV13.GainActualForwardClock
open ColdStartV13.ImplicitRowVolterra ColdStartV13.SignedAngularSource
open ColdStartV13.V13OrderedGainGeometry
namespace ColdStartV13.VisitGaussianHorizontalNativeDomain
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "X"=>V (Option Bool×ι)
local notation "Path"=>C(UnitInterval,E)

/-- The actual horizontal implicit source needs no separate mixed
regularity premise beyond the manuscript's original target conditions. -/
theorem actual {U:E→ℝ} {κ a r θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x):
    ∃Y Q:ℝ×X→Path,
      (∀p,p.1^2+θ^2<1→ContDiffAt ℝ 2 Y p ∧ ContDiffAt ℝ 2 Q p) ∧
      ∀p,p.1^2+θ^2<1→Y p=affine r p.1 θ p.2+orderedOp r p.1 θ (Q p) ∧
        ∀u,Q p u=posteriorForce (scaledPotential U a) (width r p.1 θ u) (Y p u):=by
  let a₀:NNReal:=⟨a,ha.le⟩
  let F:=scaledPotential U a
  have hF:ContDiff ℝ 1 F:=by
    let L:E→L[ℝ]E:=Real.sqrt a • ContinuousLinearMap.id ℝ E
    exact hU.comp L.contDiff
  have hGrad:=lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hInt:=scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
    hsc hU.continuous x₀ hmode)
  have hEq {b:ℝ} (hb:0<b) (y:E):meanForce (gibbs F) F b y=posteriorForce F b y:=
    meanForce_eq_gradient_smoothed hF hGrad hInt hb y
  have hG:ContDiffOn ℝ 2 (Function.uncurry (posteriorForce F)) (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
    (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2).congr (fun y hy=>(hEq hy.1 y.2).symm)
  have hForce(s:ℝ)(hs:0<s)(hsr:s≤r):LipschitzWith a₀ (posteriorForce F s):=by
    rw [←funext (hEq hs)]
    exact actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode s hs (hsr.trans hr1)
  exact VisitGaussianHorizontalJointChart.actual_paths (F:=F) (a:=a₀) (θ:=θ) 2 (by norm_num) hr hr1 hsmall hG hForce
end
end ColdStartV13.VisitGaussianHorizontalNativeDomain
#print axioms ColdStartV13.VisitGaussianHorizontalNativeDomain.actual



open Set Filter Finset MeasureTheory
open scoped ContDiff Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.GainPath ColdStartV13.GainCenterField
open ColdStartV13.GainAngleRead ColdStartV13.V13OrderedGainGeometry ColdStartV13.ImplicitRowVolterra
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.SignedAngularPackedObservation
open ColdStartV13.SignedAngularPairBochner ColdStartV13.SignedAngularFlattenMaterial
open ColdStartV13.SignedAngularTangentBank ColdStartV13.SignedAngularSkewRule
open ColdStartV13.VisitGaussianWeightedBFTC
namespace ColdStartV13.VisitGaussianHorizontalWeightedBC
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>E×E
local notation "D"=>V (ι⊕ι)
local notation "P"=>E×W
local notation "X"=>V (Option Bool×ι)
local notation "Path"=>C(UnitInterval,E)
local notation "I"=>Icc (0:ℝ) 1

theorem vectorDiv_smul (a:ℝ) (U:(ι⊕ι)→D→E) (w:D):
    vectorDiv univ (fun i z=>a • U i z) w=a • vectorDiv univ U w:=by
  change vectorDiv univ (fun i=>a • U i) w=_
  unfold vectorDiv
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  rw [fderiv_const_smul_field,smul_sub]
  simp only [Pi.smul_apply,_root_.smul_apply]
  rw [smul_comm (w i) a]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1750000 in
/-- True weighted update of the full original horizontal B=DQ.
The two Gaussian columns are exactly those of the same physical prefix
selected by the Volterra force; the spatial derivative also retains the
external center direction. The initial schedule is θ=0, T(v)=v/2. -/
theorem actual {U:E→ℝ} {κ a r θ b:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hθ:|θ|<b)
    (T:ℝ→ℝ) (hTC:ContDiff ℝ 2 T) (hT:∀v∈I,0≤T v ∧ T v<b ∧ (T v)^2+θ^2<1)
    (A:ℝ→ℝ→E→E→E) (hA₀:∀θ x w,A 0 θ x w=w)
    (hA:∀t∈Ioo (-b) b,∀θ',θ'=0 ∨ θ'=θ→∀x w,HasDerivAt (fun k=>A k θ' x w)
      ((-r) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2-θ'^2)) (x+(r*t) • A t θ' x w)) t)
    (Y Q:ℝ×X→Path)
    (hQA:∀p,p.1^2+θ^2<1→ContDiffAt ℝ 2 Q p)
    (hPhys:∀p,p.1^2+θ^2<1→Y p=affine r p.1 θ p.2+orderedOp r p.1 θ (Q p) ∧
      ∀s,Q p s=posteriorForce (scaledPotential U a) (width r p.1 θ s) (Y p s))
    (v:ℝ) (hv:v∈I) (s:UnitInterval) (ρ:ℝ) (hρ:0<ρ) (p:P):
    let Q₀:=fun η (q:P)=>Q (T η,packL q)
    let B:=fun η (q:P)=>fderiv ℝ (fun w:P=>Q₀ η w s) q
    let h:Gain:=(deriv T v*horizRamp s,0)
    let hflat:=(flatten ι).comp (gainBank h)
    let O:=fun (x:E) (w:W)=>observe r (T v) θ (Q₀ v) s (x,w)
    let J:=fun (x:E) (z:D)=>(flatten ι).comp (((fderiv ℝ (O x) (split ι z)).inverse).comp (unflatten ι))
    let J₀:=fun (x:E) (z:D)=>(fderiv ℝ (lifted r (T v) θ (Q₀ v) s) (x,split ι z)).inverse
    let C:=fun x z=>(J₀ x z).comp ((ContinuousLinearMap.inl ℝ E W).comp (hflat.adjoint.comp (J x z).adjoint))
    let Fstar:=fun (x:E) (i:ι⊕ι) (z:D)=>(ρ^2)⁻¹ • B v (x,split ι z) (C x z (basisDir i))
    let Wdiv:=fun p:P=>ρ^2 • vectorDiv univ (Fstar p.1) ((split ι).symm p.2)
    HasDerivWithinAt (fun t=>B t p) (fderiv ℝ Wdiv p) I v:=by
  intro Q₀ B h hflat O J J₀ C Fstar Wdiv
  let Y₀:=fun η (p:P)=>Y (T η,packL p)
  let Jt:Set ℝ:={t|(T t)^2+θ^2<1}
  let F:=fun q:ℝ×P=>Q₀ q.1 q.2 s
  let S:=Jt ×ˢ (univ:Set P)
  have hJt:IsOpen Jt:=isOpen_lt ((hTC.continuous.pow 2).add continuous_const) continuous_const
  have hIJ:I⊆Jt:=fun t ht=>(hT t ht).2.2
  have hS:IsOpen S:=hJt.prod isOpen_univ
  let P₀:=fun q:ℝ×P=>(T q.1,(packL (ι:=ι)) q.2)
  have hP₀:ContDiff ℝ 2 P₀:=(hTC.comp contDiff_fst).prodMk ((packL (ι:=ι)).contDiff.comp contDiff_snd)
  let ev:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ s
  have hF:ContDiffOn ℝ 2 F S:=by
    intro q hq
    have hh:ContDiffAt ℝ 2 Q (P₀ q):=hQA _ hq.1
    exact (ev.contDiff.contDiffAt.comp q (hh.comp q hP₀.contDiffAt)).contDiffWithinAt
  let M:=fun t (q:P)=>fderiv ℝ F (t,q) ((1:ℝ),(0:P))
  have hM:ContDiffOn ℝ 1 (fun q:ℝ×P=>M q.1 q.2) S:=
    (hF.fderiv_of_isOpen hS (by norm_num)).clm_apply contDiffOn_const
  have hAt(t:ℝ)(ht:t∈I)(q:P):HasDerivAt (fun y=>F (y,q)) (M t q) t:=
    ((hF.contDiffAt (hS.mem_nhds ⟨hIJ ht,mem_univ _⟩)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t q))
  have hQ₀:Differentiable ℝ (fun q:P=>Q₀ 0 q s):=by
    intro q
    have hQat:ContDiffAt ℝ 2 F (0,q):=hF.contDiffAt (hS.mem_nhds ⟨hIJ (by norm_num),mem_univ _⟩)
    exact (hQat.comp q (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hY₀:∀t∈I,∀q:P,Y₀ t q=affine r (T t) θ (packed q.1 q.2.1 q.2.2)+orderedOp r (T t) θ (Q₀ t q):=
    fun t ht q=>(hPhys (T t,packL q) (hIJ ht)).1
  have hQp:∀t∈I,∀q:P,∀u,Q₀ t q u=posteriorForce (scaledPotential U a) (width r (T t) θ u) (Y₀ t q u):=
    fun t ht q=>(hPhys (T t,packL q) (hIJ ht)).2
  have hTder:HasDerivWithinAt T (deriv T v) I v:=
    ((hTC.differentiable (by norm_num) v).hasDerivAt).hasDerivWithinAt
  have hRow:M v=Wdiv:=by
    funext q
    let z: D:=(split ι).symm q.2
    have hz:split ι z=q.2:=(split ι).apply_symm_apply _
    have hseed:(q.1,split ι z)=q:=Prod.ext rfl hz
    have L:=VisitGaussianHorizontalPrefixBC.actual hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hθ
      T hT A hA₀ hA Y₀ Q₀ hY₀ hQp v (deriv T v) hv hTder q.1 s z
    change derivWithin (fun t=>Q₀ t (q.1,split ι z) s) I v=
      vectorDiv univ (fun i w=>B v (q.1,split ι w) (C q.1 w (basisDir i))) z at L
    have hread:derivWithin (fun t=>Q₀ t q s) I v=M v q:=
      (hAt v hv q).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one v hv)
    rw [hseed,hread] at L
    change M v q=ρ^2 • vectorDiv univ (Fstar q.1) z
    dsimp only [Fstar]
    rw [vectorDiv_smul,smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hρ.ne'),one_smul]
    exact L
  have hB:=of_joint_velocity (fun t q=>Q₀ t q s) M Jt hJt hIJ hM hQ₀
    (fun t ht q=>(hAt t ht q).hasDerivWithinAt) v hv p
  rw [hRow] at hB
  exact hB
end
end ColdStartV13.VisitGaussianHorizontalWeightedBC
#print axioms ColdStartV13.VisitGaussianHorizontalWeightedBC.actual



open Set Finset
open scoped ContDiff NNReal Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainFieldLipschitz ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularPackedObservation
open ColdStartV13.GainAngleRead ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularPairBochner ColdStartV13.SignedAngularFlattenMaterial
open ColdStartV13.SignedAngularTangentBank ColdStartV13.SignedAngularSkewRule
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.QuadratureTensor
open ColdStartV13.GainActualForwardClock ColdStartV13.VisitGaussianActualSpareRead
namespace ColdStartV13.VisitGaussianScheduledHorizontalWeightedB
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>E×E
local notation "D"=>V (ι⊕ι)
local notation "P"=>E×W
local notation "X"=>V (Option Bool×ι)
local notation "Path"=>C(UnitInterval,E)
local notation "I"=>Icc (0:ℝ) 1

set_option maxRecDepth 2900 in
set_option maxHeartbeats 1100000 in
/-- Original scheduled horizontal row, with a single physical Volterra
force chosen before all τ=v and all ordered path prefixes. -/
theorem actual {U:E→ℝ} {κ a r R:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (p₀ L:ℕ) (hL:32≤L)
    (hR:0<R) (hR1:R≤1/2) (z:ℝ) (hz:z∈I):
    let T:=time p₀ R
    let θ:=tilt R (L:ℝ) z
    ∃ Y Q:ℝ×X→Path,
      (∀p,p.1^2+θ^2<1→Y p=affine r p.1 θ p.2+orderedOp r p.1 θ (Q p) ∧
        ∀u,Q p u=posteriorForce (scaledPotential U a) (width r p.1 θ u) (Y p u)) ∧
      ∀v∈I,∀s:UnitInterval,∀p:P,
        let ρ:=Real.sqrt (1-(T v)^2-θ^2)
        let Q₀:=fun η (q:P)=>Q (T η,packL q)
        let B:=fun η (q:P)=>fderiv ℝ (fun w:P=>Q₀ η w s) q
        let h:Gain:=(deriv T v*horizRamp s,0)
        let hflat:=(flatten ι).comp (gainBank h)
        let O:=fun (x:E) (w:W)=>observe r (T v) θ (Q₀ v) s (x,w)
        let J:=fun (x:E) (z:D)=>(flatten ι).comp (((fderiv ℝ (O x) (split ι z)).inverse).comp (unflatten ι))
        let J₀:=fun (x:E) (z:D)=>(fderiv ℝ (lifted r (T v) θ (Q₀ v) s) (x,split ι z)).inverse
        let C:=fun x z=>(J₀ x z).comp ((ContinuousLinearMap.inl ℝ E W).comp (hflat.adjoint.comp (J x z).adjoint))
        let Fstar:=fun (x:E) (i:ι⊕ι) (z:D)=>(ρ^2)⁻¹ • B v (x,split ι z) (C x z (basisDir i))
        let Wdiv:=fun p:P=>ρ^2 • vectorDiv univ (Fstar p.1) ((split ι).symm p.2)
        HasDerivWithinAt (fun t=>B t p) (fderiv ℝ Wdiv p) I v:=by
  intro T θ
  let u₀:=endpoint R
  let b:=(u₀+1)/2
  let e:=(1-u₀)/16
  let F:=scaledPotential U a
  let f:=meanForce (gibbs F) F
  let K:NNReal:=⟨a,ha.le⟩
  obtain ⟨hs,hs1,_,_,hGeo⟩:=VisitGaussianPhysicalCubeGeometry.actual p₀ L hR hR1 hL
  obtain ⟨e',b',he',hb',_,_,A,_,hA₀,_,_,hD⟩:=
    VisitFreshQuantAngle.same_explicit_tube hr hs hs1 f
      (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1) K
      (fun q hq hqr=>actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1))
  subst e';subst b'
  have hθ' : |θ|≤e:=(hGeo 0 (by norm_num) z hz).2.2.2.1
  have hθ : |θ|<b:=(hGeo 0 (by norm_num) z hz).2.2.2.2.1
  have hT:∀v∈I,0≤T v ∧ T v<b ∧ (T v)^2+θ^2<1:=fun v hv=>
    ⟨(hGeo v hv z hz).1.1,(hGeo v hv z hz).2.1.2,(hGeo v hv z hz).2.2.2.2.2.1⟩
  have hTC:ContDiff ℝ 2 T:=by unfold T time;fun_prop
  have hA:∀t∈Ioo (-b) b,∀θ',θ'=0 ∨ θ'=θ→∀x w,HasDerivAt (fun k=>A k θ' x w)
      ((-r) • f (r*Real.sqrt (1-t^2-θ'^2)) (x+(r*t) • A t θ' x w)) t:=by
    intro t ht θ' hθ'₀ x w
    refine hD t ht θ' ?_ x w
    rcases hθ'₀ with hθ'₀|hθ'₀
    · rw [hθ'₀,abs_zero]
      exact (abs_nonneg θ).trans hθ'
    · simpa [hθ'₀] using hθ'
  obtain ⟨Y,Q,hReg,hPhys⟩:=VisitGaussianHorizontalNativeDomain.actual (θ:=θ)
    hk ha hr hr1 hsmall hU hsc hLip x₀ hmode
  refine ⟨Y,Q,hPhys,fun v hv s p=>?_⟩
  have hρ:0<Real.sqrt (1-(T v)^2-θ^2):=Real.sqrt_pos.mpr (by linarith only [(hT v hv).2.2])
  exact VisitGaussianHorizontalWeightedBC.actual hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hθ
    T hTC hT A hA₀ hA Y Q (fun p hp=>(hReg p hp).2) hPhys v hv s _ hρ p
end
end ColdStartV13.VisitGaussianScheduledHorizontalWeightedB
#print axioms ColdStartV13.VisitGaussianScheduledHorizontalWeightedB.actual
