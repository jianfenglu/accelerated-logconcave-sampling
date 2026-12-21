import ColdStartV13.VisitGaussianHorizontalWeightedAll
import ColdStartV13.VisitGaussianInteriorTrueForce
import ColdStartV13.V13SignedAngularSkewEndpoint
import ColdStartV13.V13SignedAngularPairBochner

open Set MeasureTheory
open scoped ContDiff Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.ImplicitRowVolterra
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.GainAngleRead ColdStartV13.GainSkewScalar
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
namespace ColdStartV13.VisitGaussianInitialPrefixRead
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "Path"=>C(UnitInterval,E)

def initialPrefix (u:UnitInterval):UnitInterval:=
  ⟨((1:ℝ)+u)/2,by constructor <;> linarith only [u.2.1,u.2.2]⟩

theorem prefix_gain (t:ℝ) (u:UnitInterval):
    (orderedGain t 0 false (initialPrefix u),orderedGain t 0 true (initialPrefix u))=(t*u,0):=by
  have hu:(1/2:ℝ) ≤ (initialPrefix u : ℝ):=by
    change (1/2:ℝ)≤(1+(u:ℝ))/2
    linarith only [u.2.1]
  rw [←gainH_eq (initialPrefix u) hu]
  apply Prod.ext
  · change t*(2*((1+(u:ℝ))/2)-1)=t*u
    ring
  · rfl

/-- The exact initial scalar path at any leg prefix: the spare is never
used, and the gain is t*u (not t times the padded two-leg clock). -/
theorem scalar_prefix {U:E→ℝ} {κ a t b:ℝ}
    (hk:1≤κ) (ha:0<a) (ht:0≤t) (htb:t<b) (hb:0<b) (hd:t^2<1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (A:ℝ→ℝ→E→E→E) (hA₀:∀θ x w,A 0 θ x w=w)
    (hA:∀t∈Ioo (-b) b,∀x w,HasDerivAt (fun k=>A k 0 x w)
      ((-1:ℝ) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (Real.sqrt (1-t^2)) (x+t • A t 0 x w)) t)
    (x w g:E) (Y Q:Path)
    (hY:Y=affine 1 t 0 (packed x w g)+orderedOp 1 t 0 Q)
    (hQ:∀s,Q s=posteriorForce (scaledPotential U a) (width 1 t 0 s) (Y s))
    (u:UnitInterval):
    let F:=scaledPotential U a
    obs 1 t 0 w g Q (initialPrefix u)=(A (t*u) 0 x w,g) ∧
      Q (initialPrefix u)=axisForce (gibbs F) F 1 x (t*u) (A (t*u) 0 x w):=by
  intro F
  have hdisk:t^2+(0:ℝ)^2<1:=by simpa using hd
  have hA':∀l∈Ioo (-b) b,∀θ,θ=0∨θ=0→∀x w,HasDerivAt (fun k=>A k θ x w)
    ((-1:ℝ) • meanForce (gibbs F) F (1*Real.sqrt (1-l^2-θ^2)) (x+(1*l) • A l θ x w)) l:=by
    intro l hl θ hθ x w
    have e:θ=0:=hθ.elim id id
    subst θ
    simpa using hA l hl x w
  have hRead:=VisitGaussianInteriorTrueForce.at_prefix hk ha (by norm_num:0<(1:ℝ)) le_rfl
    ht htb (by simpa using hb:|(0:ℝ)|<b) hU hsc hLip x₀ hmode hdisk
    x w g A hA₀ hA' Y Q hY hQ
  have hu:(1/2:ℝ) ≤ (initialPrefix u : ℝ):=by
    change (1/2:ℝ)≤(1+(u:ℝ))/2
    linarith only [u.2.1]
  have hGain:t*(2*(initialPrefix u:ℝ)-1)=t*(u:ℝ):=by dsimp [initialPrefix];ring
  have hO:obs 1 t 0 w g Q (initialPrefix u)=(A (t*u) 0 x w,g):=by
    rw [(hRead.2.1 _ hu),hGain]
    simp [orderedRead,shiftedCenter,hA₀]
  have hQm:=ColdStartV13.VisitGaussianScalarEndpoints.force_actual hk ha (by norm_num:0<(1:ℝ)) le_rfl
    hU hsc hLip x₀ hmode hdisk Y Q hQ
  have hP:=pairForce_obs 1 t 0 x w g F Y Q hY hQm (initialPrefix u) (prefix_gain t u).symm
  rw [hO,one_smul,VisitGaussianScalarEndpoints.hforce] at hP
  exact ⟨hO,hP.symm⟩
end
end ColdStartV13.VisitGaussianInitialPrefixRead
#print axioms ColdStartV13.VisitGaussianInitialPrefixRead.scalar_prefix



open Finset Set
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularSkewRule
open ColdStartV13.SignedAngularPairBochner ColdStartV13.SignedAngularProductDiv
namespace ColdStartV13.VisitGaussianInitialSpareProjection
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "D"=>V (ι⊕ι)

def active:D→L[ℝ]E:=(ContinuousLinearMap.fst ℝ E E).comp (split ι).toContinuousLinearMap
def insert:E→L[ℝ]D:=(split ι).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E E)

omit [DecidableEq ι] in
theorem active_insert(w:E):active (insert w)=w:=by
  change (split ι ((split ι).symm (w,0))).1=w
  rw [(split ι).apply_symm_apply]

omit [DecidableEq ι] in
theorem split_insert (w:E):split ι (insert w)=(w,0):=(split ι).apply_symm_apply _

omit [DecidableEq ι] in
theorem deriv_of_active (U:D→E) (hU:∀z,U z=U (insert (active z))) (w:E):
    fderiv ℝ U (insert w)=(fderiv ℝ (fun y:E=>U (insert y)) w).comp active:=by
  let G:=fun y:E=>U (insert y)
  by_cases hG:DifferentiableAt ℝ G w
  · have hd:DifferentiableAt ℝ G (active (insert w)):=by rwa [active_insert]
    have h:=hd.hasFDerivAt.comp (insert w) (active (ι:=ι)).hasFDerivAt
    have he:G ∘ (active (ι:=ι))=U:=funext (fun z=>(hU z).symm)
    rw [he,active_insert] at h
    exact h.fderiv
  · have hd:¬DifferentiableAt ℝ U (insert w):=fun h=>hG (h.comp w (insert (ι:=ι)).differentiableAt)
    rw [fderiv_zero_of_not_differentiableAt hd,show fderiv ℝ (fun y:E=>U (insert y)) w=0 from
      fderiv_zero_of_not_differentiableAt hG,ContinuousLinearMap.zero_comp]

/-- The second seed here is exactly unused, not marginalized through
a bound or replaced by an independent source. At its zero slice its
score and spatial derivative both vanish, leaving the true one-seed
divergence on the first source. -/
theorem lower_vector (U:(ι⊕ι)→D→E) (hU:∀j z,U j z=U j (insert (active z))) (w:E):
    vectorDiv univ U (insert w)=vectorDiv univ (fun i z=>U (Sum.inl i) (insert z)) w:=by
  classical
  unfold vectorDiv
  rw [Fintype.sum_sum_type]
  have hPos(i:ι):(insert w) (Sum.inl i)=w i:=
    congrArg (fun p:E×E=>p.1 i) (split_insert w)
  have hNeg(i:ι):(insert w) (Sum.inr i)=0:=
    congrArg (fun p:E×E=>p.2 i) (split_insert w)
  have hL(i:ι):active (basisDir (Sum.inl i:ι⊕ι))=basisDir i:=by
    change (split ι (basisDir (Sum.inl i))).1=_
    rw [split_basis]
    rfl
  have hR(i:ι):active (basisDir (Sum.inr i:ι⊕ι))=0:=by
    change (split ι (basisDir (Sum.inr i))).1=_
    rw [split_basis]
    rfl
  simp_rw [deriv_of_active _ (hU _),ContinuousLinearMap.comp_apply,hPos,hNeg,hL,hR,
    zero_smul,map_zero,sub_zero,Finset.sum_const_zero,add_zero]
end
end ColdStartV13.VisitGaussianInitialSpareProjection
#print axioms ColdStartV13.VisitGaussianInitialSpareProjection.lower_vector



open Set Finset MeasureTheory
open scoped ContDiff Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.ImplicitRowVolterra
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.SignedAngularPackedObservation ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularFlattenMaterial ColdStartV13.SignedAngularTangentBank
open ColdStartV13.SignedAngularPairBochner ColdStartV13.SignedAngularSkewRule
open ColdStartV13.GainPath ColdStartV13.GainAngleRead ColdStartV13.GainSkewScalar
open ColdStartV13.VisitGaussianInitialPrefixRead ColdStartV13.VisitGaussianInitialSpareProjection
open ColdStartV13.VisitGaussianWeightedBFTC ColdStartV13.VisitGaussianHorizontalWeightedBC
namespace ColdStartV13.VisitGaussianInitialWeightedBC
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "D"=>V (ι⊕ι)
local notation "W"=>E×E
local notation "P"=>E×W
local notation "X"=>V (Option Bool×ι)
local notation "Path"=>C(UnitInterval,E)
local notation "I"=>Icc (0:ℝ) 1
local notation "padNoise"=>VisitGaussianInitialSpareProjection.insert (ι:=ι)
local notation "activeNoise"=>VisitGaussianInitialSpareProjection.active (ι:=ι)

/-- Scaling does not change which Gaussian column is active. -/
theorem scalarNoiseDiv_smul (a:ℝ) (H:ι→E→E) (w:E):
    vectorDiv univ (fun i z=>a • H i z) w=a • vectorDiv univ H w:=by
  change vectorDiv univ (fun i=>a • H i) w=_
  unfold vectorDiv
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  rw [fderiv_const_smul_field,smul_sub]
  simp only [Pi.smul_apply,_root_.smul_apply]
  rw [smul_comm (w i) a]

theorem fderiv_translate {V Y:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F:V→Y) (d:V) (e:Y)
    (h:∀p,F (p+d)=F p+e) (p:V):
    fderiv ℝ F (p+d)=fderiv ℝ F p:=by
  have H:=congrArg (fun f:V→Y=>fderiv ℝ f p) (funext h)
  simpa only [fderiv_comp_add_right,fderiv_add_const] using H

def initialSeedCut:P→L[ℝ]W:=(ContinuousLinearMap.fst ℝ E W).prod
  ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E W))

/-- Restrict the literal full prefix inverse column to the one real
Gaussian input and the scale-one center. -/
def projectedInitialC (t:ℝ) (Q:P→Path) (u:UnitInterval) (x w:E):E→L[ℝ]W:=
  let z:=padNoise w
  let h:Gain:=((1/2:ℝ)*horizRamp u,0)
  let hflat:=(flatten ι).comp (gainBank h)
  let O:=fun y:W=>observe 1 t 0 Q u (x,y)
  let J:=(flatten ι).comp (((fderiv ℝ O (split ι z)).inverse).comp (unflatten ι))
  let J₀:=(fderiv ℝ (lifted 1 t 0 Q u) (x,split ι z)).inverse
  let C:=J₀.comp ((ContinuousLinearMap.inl ℝ E W).comp (hflat.adjoint.comp J.adjoint))
  initialSeedCut.comp (C.comp padNoise)

set_option maxRecDepth 3100 in
set_option maxHeartbeats 2400000 in
/-- Original initial parameter v=2t at every prefix of the actual
single-seed trajectory. A zero spare is used only as a coordinate slice
to derive the identity: the derivative and the adjoint below genuinely
act on one seed and the original center. -/
theorem actual {U:E→ℝ} {κ a b:ℝ} (hk:1≤κ) (ha:0<a) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hb:1/2<b)
    (A:ℝ→ℝ→E→E→E) (hA₀:∀θ x w,A 0 θ x w=w)
    (hA:∀t∈Ioo (-b) b,∀x w,HasDerivAt (fun k=>A k 0 x w)
      ((-1:ℝ) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (Real.sqrt (1-t^2)) (x+t • A t 0 x w)) t)
    (v:ℝ) (hv:v∈I) (s:UnitInterval) (ρ:ℝ) (hρ:0<ρ) (p:W):
    let T:=fun v:ℝ=>v/2
    let F:=scaledPotential U a
    let q:=fun v (p:W)=>axisForce (gibbs F) F 1 p.1 (T v*s) (A (T v*s) 0 p.1 p.2)
    let B₁:=fun v (p:W)=>fderiv ℝ (q v) p
    ∃ Y Q:ℝ×X→Path,
      (∀p,p.1^2+(0:ℝ)^2<1→Y p=affine 1 p.1 0 p.2+orderedOp 1 p.1 0 (Q p) ∧
        ∀u,Q p u=posteriorForce F (width 1 p.1 0 u) (Y p u)) ∧
      let C:=projectedInitialC (T v) (fun p:P=>Q (T v,packL p)) (initialPrefix s)
      let Fstar:=fun (x:E) (i:ι) (w:E)=>(ρ^2)⁻¹ • B₁ v (x,w) (C x w (basisDir i))
      let Wdiv:=fun p:W=>ρ^2 • vectorDiv univ (Fstar p.1) p.2
      HasDerivWithinAt (fun t=>q t p) (Wdiv p) I v ∧
        HasDerivWithinAt (fun t=>B₁ t p) (fderiv ℝ Wdiv p) I v:=by
  intro T F q B₁
  let u:=initialPrefix s
  let drop:P→L[ℝ]W:=initialSeedCut
  let pad:W→L[ℝ]P:=(ContinuousLinearMap.fst ℝ E E).prod
    ((ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E))
  have hT(v:ℝ)(hv:v∈I):0≤T v ∧ T v<b ∧ (T v)^2+(0:ℝ)^2<1:=by
    have h1:0≤T v:=div_nonneg hv.1 (by norm_num)
    have h2:T v≤1/2:=div_le_div_of_nonneg_right hv.2 (by norm_num)
    have h3:(T v)^2≤(1/2:ℝ)^2:=pow_le_pow_left₀ h1 h2 2
    refine ⟨h1,h2.trans_lt hb,?_⟩
    calc
      (T v)^2+(0:ℝ)^2=(T v)^2:=by simp
      _≤(1/2:ℝ)^2:=h3
      _<1:=by norm_num
  have hA':∀t∈Ioo (-b) b,∀θ:ℝ,θ=0∨θ=0→∀x w,HasDerivAt (fun k=>A k θ x w)
      ((-1:ℝ) • meanForce (gibbs F) F (1*Real.sqrt (1-t^2-θ^2))
        (x+(1*t) • A t θ x w)) t:=by
    intro t ht θ hθ x w
    have e:θ=0:=hθ.elim id id
    subst θ
    simpa using hA t ht x w
  obtain ⟨Y,Q,hReg,hPhys⟩:=VisitGaussianHorizontalNativeDomain.actual (r:=1) (θ:=0)
    hk ha (by norm_num) le_rfl hsmall hU hsc hLip x₀ hmode
  let Q₀:=fun t (p:P)=>Q (T t,packL p)
  let Y₀:=fun t (p:P)=>Y (T t,packL p)
  have hY₀:∀t∈I,∀p:P,Y₀ t p=affine 1 (T t) 0 (packed p.1 p.2.1 p.2.2)+orderedOp 1 (T t) 0 (Q₀ t p):=
    fun t ht p=>(hPhys (T t,packL p) (hT t ht).2.2).1
  have hQ₀:∀t∈I,∀p:P,∀s,Q₀ t p s=posteriorForce F (width 1 (T t) 0 s) (Y₀ t p s):=
    fun t ht p=>(hPhys (T t,packL p) (hT t ht).2.2).2
  have hRead(t:ℝ)(ht:t∈I)(p:P):
      observe 1 (T t) 0 (Q₀ t) u p=(A (T t*s) 0 p.1 p.2.1,p.2.2) ∧
        Q₀ t p u=q t (drop p):=
    scalar_prefix hk ha (hT t ht).1 (hT t ht).2.1 (by linarith)
      (by simpa using (hT t ht).2.2) hU hsc hLip x₀ hmode A hA₀ hA
      p.1 p.2.1 p.2.2 (Y₀ t p) (Q₀ t p) (hY₀ t ht p) (hQ₀ t ht p) s
  let B:=fun z:P=>fderiv ℝ (fun p:P=>Q₀ v p u) z
  let h:Gain:=((1/2:ℝ)*horizRamp u,0)
  let hflat:=(flatten ι).comp (gainBank h)
  let O:=fun (x:E) (w:W)=>observe 1 (T v) 0 (Q₀ v) u (x,w)
  let L:=lifted 1 (T v) 0 (Q₀ v) u
  let J:=fun (x:E) (z:D)=>(flatten ι).comp (((fderiv ℝ (O x) (split ι z)).inverse).comp (unflatten ι))
  let J₀:=fun (x:E) (z:D)=>(fderiv ℝ L (x,split ι z)).inverse
  let C:=fun x z=>(J₀ x z).comp ((ContinuousLinearMap.inl ℝ E W).comp (hflat.adjoint.comp (J x z).adjoint))
  let C₁:=fun (x w:E)=>drop.comp ((C x (padNoise w)).comp padNoise)
  refine ⟨Y,Q,hPhys,?_⟩
  let Jt:Set ℝ:={t|(T t)^2+(0:ℝ)^2<1}
  let S:=Jt ×ˢ (univ:Set W)
  let f:=fun q:ℝ×W=>Q₀ q.1 (pad q.2) u
  let P₀:=fun q:ℝ×W=>(T q.1,(packL (ι:=ι)) (pad q.2))
  have hTC:ContDiff ℝ 2 T:=((contDiff_id (𝕜:=ℝ)).div_const _)
  have hJt:IsOpen Jt:=isOpen_lt ((hTC.continuous.pow 2).add continuous_const) continuous_const
  have hIJ:I⊆Jt:=fun t ht=>(hT t ht).2.2
  have hS:IsOpen S:=hJt.prod isOpen_univ
  have hP₀:ContDiff ℝ 2 P₀:=(hTC.comp contDiff_fst).prodMk
    ((packL (ι:=ι)).contDiff.comp (pad.contDiff.comp contDiff_snd))
  let ev:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ u
  have hf:ContDiffOn ℝ 2 f S:=fun q hq=>
    (ev.contDiff.contDiffAt.comp q (((hReg (P₀ q) hq.1).2).comp q hP₀.contDiffAt)).contDiffWithinAt
  have he(t:ℝ)(ht:t∈I)(p:W):f (t,p)=q t p:=(hRead t ht (pad p)).2
  have hqdiff(p:W):DifferentiableAt ℝ (q v) p:=by
    rw [show q v=fun p:W=>f (v,p) from funext (fun p=>(he v hv p).symm)]
    exact ((hf.contDiffAt (hS.mem_nhds ⟨hIJ hv,mem_univ _⟩)).comp p
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hB(z:P):B z=(B₁ v (drop z)).comp drop:=by
    have he':(fun p:P=>Q₀ v p u)=q v ∘ drop:=funext (fun p=>(hRead v hv p).2)
    rw [show B z=fderiv ℝ (fun p:P=>Q₀ v p u) z from rfl,he']
    exact (((hqdiff (drop z)).hasFDerivAt).comp z drop.hasFDerivAt).fderiv
  have hJ(x w g:E):J x ((split ι).symm (w,g))=J x (padNoise w):=by
    have hd:=fderiv_translate (O x) (0,g) (0,g) (fun z=>by
      change observe 1 (T v) 0 (Q₀ v) u (x,z+(0,g))=observe 1 (T v) 0 (Q₀ v) u (x,z)+(0,g)
      rw [(hRead v hv (x,z+(0,g))).1,(hRead v hv (x,z)).1]
      simp) (w,0)
    simp only [J,(split ι).apply_symm_apply,split_insert]
    simpa using congrArg (fun d:W→L[ℝ]W=>(flatten ι).comp (d.inverse.comp (unflatten ι))) hd
  have hJ₀(x w g:E):J₀ x ((split ι).symm (w,g))=J₀ x (padNoise w):=by
    have hd:=fderiv_translate L (0,0,g) (0,0,g) (fun z=>by
      change (z.1+(0:E),observe 1 (T v) 0 (Q₀ v) u (z+(0,0,g)))=
        (z.1,observe 1 (T v) 0 (Q₀ v) u z)+(0,0,g)
      rw [(hRead v hv (z+(0,0,g))).1,(hRead v hv z).1]
      simp) (x,w,0)
    simp only [J₀,(split ι).apply_symm_apply,split_insert]
    simpa using congrArg (fun d:P→L[ℝ]P=>d.inverse) hd
  let V:=fun (x:E) (i:ι⊕ι) (z:D)=>B (x,split ι z) (C x z (basisDir i))
  have hActive(x:E)(i:ι⊕ι)(z:D):V x i z=V x i (padNoise (activeNoise z)):=by
    have hC:C x z=C x (padNoise (activeNoise z)):=by
      dsimp only [C]
      have h:=hJ x (split ι z).1 (split ι z).2
      have h₀:=hJ₀ x (split ι z).1 (split ι z).2
      rw [show ((split ι).symm ((split ι z).1,(split ι z).2))=z from (split ι).symm_apply_apply z] at h h₀
      exact congrArg₂ (fun (A:P→L[ℝ]P) (B:D→L[ℝ]D)=>A.comp ((ContinuousLinearMap.inl ℝ E W).comp (hflat.adjoint.comp B.adjoint))) h₀ h
    dsimp only [V]
    rw [hC,hB,hB,split_insert]
    rfl
  have hi(i:ι):padNoise (basisDir i)=basisDir (Sum.inl i):=by
    apply (split ι).injective
    rw [split_insert,split_basis]
    rfl
  have hLower(p:W):vectorDiv univ (V p.1) (padNoise p.2)=
      vectorDiv univ (fun i w=>B₁ v (p.1,w) (C₁ p.1 w (basisDir i))) p.2:=by
    rw [lower_vector _ (hActive p.1)]
    congr 1
    funext i w
    simp only [V,split_insert,hB,C₁,ContinuousLinearMap.comp_apply,hi]
    rfl
  have htDer:HasDerivWithinAt T (1/2:ℝ) I v:=by
    simpa only [T,id_eq] using ((hasDerivAt_id v).div_const (2:ℝ)).hasDerivWithinAt
  let M:=fun t (p:W)=>fderiv ℝ f (t,p) ((1:ℝ),(0:W))
  have hM:ContDiffOn ℝ 1 (fun q:ℝ×W=>M q.1 q.2) S:=
    (hf.fderiv_of_isOpen hS (by norm_num)).clm_apply contDiffOn_const
  have hTime(t:ℝ)(ht:t∈I)(p:W):HasDerivWithinAt (fun y=>f (y,p)) (M t p) I t:=
    (((hf.contDiffAt (hS.mem_nhds ⟨hIJ ht,mem_univ _⟩)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))).hasDerivWithinAt
  have hTime₁(t:ℝ)(ht:t∈I)(p:W):HasDerivWithinAt (fun y=>q y p) (M t p) I t:=
    (hTime t ht p).congr_of_mem (fun y hy=>(he y hy p).symm) ht
  let Fstar:=fun (x:E) (i:ι) (w:E)=>(ρ^2)⁻¹ • B₁ v (x,w) (C₁ x w (basisDir i))
  let Wdiv:=fun p:W=>ρ^2 • vectorDiv univ (Fstar p.1) p.2
  have hRow:M v=Wdiv:=by
    funext p
    have h0:=VisitGaussianHorizontalPrefixBC.actual hk ha (by norm_num:0<(1:ℝ)) le_rfl hsmall
      hU hsc hLip x₀ hmode (by simpa using (show 0<b by linarith):|(0:ℝ)|<b)
      T hT A hA₀ hA' Y₀ Q₀ hY₀ hQ₀ v (1/2:ℝ) hv htDer p.1 u (padNoise p.2)
    change derivWithin (fun t=>Q₀ t (p.1,split ι (padNoise p.2)) u) I v=
      vectorDiv univ (V p.1) (padNoise p.2) at h0
    rw [split_insert,hLower] at h0
    have hh:derivWithin (fun t=>Q₀ t (p.1,p.2,0) u) I v=M v p:=
      (hTime v hv p).derivWithin (uniqueDiffOn_Icc zero_lt_one v hv)
    rw [hh] at h0
    unfold Wdiv Fstar
    rw [scalarNoiseDiv_smul,smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hρ.ne'),one_smul]
    exact h0
  have hInitial:Differentiable ℝ (fun p:W=>f (0,p)):=by
    intro p
    exact ((hf.contDiffAt (hS.mem_nhds ⟨hIJ (by norm_num),mem_univ _⟩)).comp p
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hBtime:=of_joint_velocity (fun t p=>f (t,p)) M Jt hJt hIJ hM hInitial hTime v hv p
  have hB₁(t:ℝ)(ht:t∈I):B₁ t p=fderiv ℝ (fun p:W=>f (t,p)) p:=by
    exact congrArg (fun Q:W→E=>fderiv ℝ Q p) (funext (fun p=>(he t ht p).symm))
  rw [hRow] at hBtime
  have hQtime:=hTime₁ v hv p
  rw [hRow] at hQtime
  exact ⟨hQtime,hBtime.congr_of_mem hB₁ hv⟩
end
end ColdStartV13.VisitGaussianInitialWeightedBC
#print axioms ColdStartV13.VisitGaussianInitialWeightedBC.actual
