import ColdStartV13.VisitGaussianInteriorTrueForce
import ColdStartV13.V13SignedAngularSpatialAnalytic
import ColdStartV13.V13SignedAngularPackedObservation
import ColdStartV13.V13SignedAngularSingleCoefficient

open Set Finset MeasureTheory InnerProductSpace
open scoped ContDiff Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.GainPath ColdStartV13.GainCenterField
open ColdStartV13.GainAngleRead ColdStartV13.V13OrderedGainGeometry ColdStartV13.ImplicitRowVolterra
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.SignedAngularPackedObservation
open ColdStartV13.SignedAngularSpatialAnalytic ColdStartV13.SignedAngularFlattenMaterial
open ColdStartV13.SignedAngularMaterialLaw ColdStartV13.SignedAngularTangentBank
open ColdStartV13.SignedAngularSkewEndpoint ColdStartV13.SignedAngularSkewRule
open ColdStartV13.SignedAngularCenterFactor ColdStartV13.SignedAngularSingleCoefficient
open ColdStartV13.SignedAngularPairBochner
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
namespace ColdStartV13.VisitGaussianHorizontalPrefixBC
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>E×E
local notation "D"=>V (ι⊕ι)
local notation "X"=>E×W
local notation "Path"=>C(UnitInterval,E)
local notation "I"=>Icc (0:ℝ) 1

omit [DecidableEq ι] in
/-- A parameter tangent sharing the same one-dimensional gain direction
with the segment velocity contributes no integrated skew correction.
No division by the current gain is used, including on the zero row. -/
theorem collinear_skew (J:D→L[ℝ]D) (H:E→L[ℝ]E) (e:E→L[ℝ]D) (a b:ℝ):
    SignedAngularSkewNorm.skewBank J H (a • e) (b • e)=0:=by
  have hadj(c:ℝ):(c • e).adjoint=c • e.adjoint:=by
    simp
  simp only [SignedAngularSkewNorm.skewBank,hadj,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul,smul_smul,mul_comm a b,sub_self,
    ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp]

set_option maxRecDepth 2400 in
set_option maxHeartbeats 320000 in
omit [DecidableEq ι] in
/-- The exact v-tangent and each physical leg slope yield the zero
skew column, including the common midpoint and the zero horizontal row. -/
theorem actual_skew_zero (J:D→L[ℝ]D) (H:E→L[ℝ]E) (t θ dt:ℝ) (s:UnitInterval) :
    let pad:=fun (h:Gain)=>(flatten ι).comp (gainBank h)
    let h:Gain:=(dt*horizRamp s,0)
    ((s:ℝ)≤1/2 → SignedAngularSkewNorm.skewBank J H (pad h) (pad (0,2*θ))=0) ∧
    ((1/2:ℝ)≤s → SignedAngularSkewNorm.skewBank J H (pad h) (pad (2*t,0))=0):=by
  intro pad h
  have hpad(c:ℝ):pad (c,0)=c • pad (1,0):=by
    have he:((c,0):Gain)=c • ((1,0):Gain):=by ext <;> simp
    change (flatten ι).comp (gainBank (c,0))=c • ((flatten ι).comp (gainBank (1,0)))
    rw [he,map_smul,ContinuousLinearMap.comp_smul]
  refine ⟨fun hs=>?_,fun _=>?_⟩
  · have hγ:horizRamp s=0:=max_eq_right (by linarith)
    have hh:h=(0:Gain):=by ext <;> simp [h,hγ]
    have h0:pad 0=0:=by
      change (flatten ι).comp (gainBank 0)=0
      rw [map_zero,ContinuousLinearMap.comp_zero]
    rw [hh,h0]
    simp [SignedAngularSkewNorm.skewBank]
  · change SignedAngularSkewNorm.skewBank J H (pad (dt*horizRamp s,0)) (pad (2*t,0))=0
    let e:E→L[ℝ]D:=pad (1,0)
    have hfirst:pad (dt*horizRamp s,0)=(dt*horizRamp s) • e:=hpad (dt*horizRamp s)
    have hsecond:pad (2*t,0)=(2*t) • e:=hpad (2*t)
    have hzero:SignedAngularSkewNorm.skewBank J H ((dt*horizRamp s) • e) ((2*t) • e)=0:=
      collinear_skew (ι:=ι) J H e (dt*horizRamp s) (2*t)
    rw [hfirst,hsecond]
    exact hzero

set_option maxRecDepth 2800 in
set_option maxHeartbeats 1900000 in
/-- Exact reg:jets on the actual horizontal gain path, at every prefix.
The vertical prefix is independent of this parameter. On the horizontal
prefix the observation variation is already the physical material
velocity, so C is its literal center column; the skew correction is zero. -/
theorem actual {U:E→ℝ} {κ a r θ b:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hθ:|θ|<b)
    (T:ℝ→ℝ) (hT:∀v∈I,0≤T v ∧ T v<b ∧ (T v)^2+θ^2<1)
    (A:ℝ→ℝ→E→E→E) (hA₀:∀θ x w,A 0 θ x w=w)
    (hA:∀t∈Ioo (-b) b,∀θ',θ'=0 ∨ θ'=θ→∀x w,HasDerivAt (fun k=>A k θ' x w)
      ((-r) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2-θ'^2)) (x+(r*t) • A t θ' x w)) t)
    (Y Q:ℝ→X→Path)
    (hY:∀v∈I,∀p:X,Y v p=affine r (T v) θ (packed p.1 p.2.1 p.2.2)+orderedOp r (T v) θ (Q v p))
    (hQ:∀v∈I,∀p u,Q v p u=posteriorForce (scaledPotential U a) (width r (T v) θ u) (Y v p u))
    (v dT:ℝ) (hv:v∈I) (hTv:HasDerivWithinAt T dT I v) (x:E) (s:UnitInterval) (p:D):
    let h:Gain:=(dT*horizRamp s,0)
    let hflat:=(flatten ι).comp (gainBank h)
    let O:=fun w:W=>observe r (T v) θ (Q v) s (x,w)
    let J:=fun w:D=>(flatten ι).comp (((fderiv ℝ O (split ι w)).inverse).comp (unflatten ι))
    let J₀:=fun w:D=>(fderiv ℝ (lifted r (T v) θ (Q v) s) (x,split ι w)).inverse
    let B:=fun w:D=>fderiv ℝ (fun q:X=>Q v q s) (x,split ι w)
    let C:=fun w:D=>(J₀ w).comp ((ContinuousLinearMap.inl ℝ E W).comp (hflat.adjoint.comp (J w).adjoint))
    derivWithin (fun η=>Q η (x,split ι p) s) I v =
      vectorDiv univ (fun i w=>B w (C w (basisDir i))) p:=by
  intro h hflat O J J₀ B C
  let F:=scaledPotential U a
  let μ:=gibbs F
  let f:=meanForce μ F
  let γ:=horizRamp (s:ℝ)
  let Od:=fun η (w:W)=>observe r (T η) θ (Q η) s (x,w)
  let g:=fun η=>(orderedGain (T η) θ false s,orderedGain (T η) θ true s)
  let P:=fun q:Gain×W=>pairForce μ F r (r • x) q.1 q.2
  have hQA:ContDiff ℝ 2 (Q v):=by
    let Pw:V (Option Bool×ι)→L[ℝ]X:=unpackL
    have hY'(w:V (Option Bool×ι)):
        (Y v ∘ Pw) w=affine r (T v) θ w+orderedOp r (T v) θ ((Q v ∘ Pw) w):=by
      have H:=hY v hv (Pw w)
      change Y v (Pw w)=affine r (T v) θ (packL (Pw w))+_ at H
      rwa [show packL (Pw w)=w from pack_unpack w] at H
    have hQ' (w:V (Option Bool×ι)) (u:UnitInterval):
        (Q v ∘ Pw) w u=posteriorForce F (width r (T v) θ u) ((Y v ∘ Pw) w u):=hQ v hv (Pw w) u
    have H:=actual_force_spatial_analytic hk ha hr hr1 hsmall hU hsc hLip x₀ hmode (hT v hv).2.2
      (Y v ∘ Pw) (Q v ∘ Pw) hY' hQ'
    have HC:=H.comp (packL (ι:=ι)).contDiff
    have he:(Q v ∘ Pw) ∘ packL=Q v:=funext fun w=>congrArg (Q v) (unpack_pack w)
    exact he ▸ HC.of_le (by simp)
  have hPq(η:ℝ)(hη:η∈I)(w:W):P (g η,Od η w)=Q η (x,w) s:=by
    have Hq:=ColdStartV13.VisitGaussianScalarEndpoints.force_actual hk ha hr hr1 hU hsc hLip x₀ hmode
      (hT η hη).2.2 (Y η (x,w)) (Q η (x,w)) (hQ η hη (x,w))
    exact pairForce_obs r (T η) θ x w.1 w.2 F (Y η (x,w)) (Q η (x,w)) (hY η hη (x,w)) Hq s rfl
  have hG:HasDerivWithinAt g h I v:=by
    change HasDerivWithinAt (fun u=>(T u*γ,θ*vertRamp s)) (dT*γ,0) I v
    exact (hTv.mul_const γ).prodMk (hasDerivWithinAt_const v I _)
  have hO(w:W):HasDerivWithinAt (fun η=>Od η w) (physicalDrift r h (P (g v,Od v w))) I v:=by
    have hpref(η:ℝ)(hη:η∈I):=
      VisitGaussianInteriorTrueForce.at_prefix hk ha hr hr1 (hT η hη).1 (hT η hη).2.1 hθ hU hsc hLip x₀ hmode
        (hT η hη).2.2 x w.1 w.2 A hA₀ hA (Y η (x,w)) (Q η (x,w)) (hY η hη (x,w)) (hQ η hη (x,w))
    by_cases hs:(s:ℝ)≤1/2
    · have hγ:γ=0:=max_eq_right (by linarith)
      have he:physicalDrift r h (P (g v,Od v w))=0:=by
        change ((dT*γ) • (-r • P (g v,Od v w)),(0:ℝ) • (-r • P (g v,Od v w)))=0
        rw [hγ,mul_zero]
        simp
      rw [he]
      exact (hasDerivWithinAt_const v I (w.1,A (2*θ*s) 0 (r • x) w.2)).congr_of_mem
        (fun η hη=>(hpref η hη).1 s hs) hv
    · have hs':(1/2:ℝ)≤s:=le_of_lt (lt_of_not_ge hs)
      have hγ:γ=2*(s:ℝ)-1:=max_eq_left (by linarith)
      let aT:=fun η=>T η*γ
      let c:=A θ 0 (r • x) w.2
      let y:=shiftedCenter A r (r • x) w.2 θ
      have hEq(η:ℝ)(hη:η∈I):Od η w=(A (aT η) θ y w.1,c):=by
        simpa only [Od,observe,aT,hγ,orderedRead,y,c] using (hpref η hη).2.1 s hs'
      have hv₀:0≤aT v:=mul_nonneg (hT v hv).1 (ramp_bounds s).2.2.1
      have hv₁:aT v≤T v:=mul_le_of_le_one_right (hT v hv).1 (ramp_bounds s).2.2.2
      have hb:0<b:=(hT v hv).1.trans_lt (hT v hv).2.1
      have hA':=hA (aT v) ⟨by linarith only [hv₀,hb],hv₁.trans_lt (hT v hv).2.1⟩ θ (Or.inr rfl) y w.1
      have hAct:HasDerivWithinAt aT (dT*γ) I v:=hTv.mul_const γ
      have hh:HasDerivWithinAt (fun η=>(A (aT η) θ y w.1,c))
          ((dT*γ) • ((-r) • f (r*Real.sqrt (1-(aT v)^2-θ^2)) (y+(r*aT v) • A (aT v) θ y w.1)),0) I v:=
        (hA'.scomp_hasDerivWithinAt v hAct).prodMk (hasDerivWithinAt_const v I c)
      have hgain:g v=(aT v,θ):=by
        change (orderedGain (T v) θ false s,orderedGain (T v) θ true s)=(aT v,θ)
        rw [←gainH_eq s hs']
        simp only [gainH,aT,hγ]
      have hb':f (r*Real.sqrt (1-(aT v)^2-θ^2)) (y+(r*aT v) • A (aT v) θ y w.1)=P (g v,Od v w):=by
        have hright:P (g v,Od v w)=P ((aT v,θ),(A (aT v) θ y w.1,c)):=
          congrArg P (Prod.ext hgain (hEq v hv))
        rw [hright]
        change f (r*Real.sqrt (1-(aT v)^2-θ^2)) (y+(r*aT v) • A (aT v) θ y w.1)=
          f (r*radius (aT v,θ)) (r • x+r • ((aT v) • A (aT v) θ y w.1+θ • c))
        unfold radius
        rw [sub_add_eq_sub_sub]
        congr 1
        dsimp [y,shiftedCenter,c]
        simp only [smul_add,smul_smul]
        abel
      rw [hb'] at hh
      have hres:=hh.congr_of_mem hEq hv
      simpa only [physicalDrift,h,γ,zero_smul] using hres
  have hg:g v∈disk:=by
    change (orderedGain (T v) θ false s)^2+(orderedGain (T v) θ true s)^2<1
    obtain ⟨h₁,h₂⟩:=orderedGain_sq_le (T v) θ s
    exact (add_le_add h₁ h₂).trans_lt (hT v hv).2.2
  have hPC:ContDiffAt ℝ 1 P (g v,Od v (split ι p)):=
    pair_readout_smooth hk ha hr hU hsc hLip x₀ hmode (r • x) (g v,Od v (split ι p)) hg
  let M:=fun w:D=>fderiv ℝ P (g v,Od v (split ι w))
    (h,physicalDrift r h (P (g v,Od v (split ι w))))
  have hDer:HasDerivWithinAt (fun η=>Q η (x,split ι p) s) (M p) I v:=
    (((hPC.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt v
      (hG.prodMk (hO (split ι p)))).congr_of_mem (fun η hη=>(hPq η hη (split ι p)).symm) hv)
  rw [hDer.derivWithin (uniqueDiffOn_Icc zero_lt_one v hv)]
  let H:=fun w:D=>fderiv ℝ (posteriorForce F (r*radius (g v))) (liftedCenter r (g v) (r • x,O (split ι w)))
  have hM:=flat_material hk ha hr hr1 (hT v hv).2.2 hU hsc hLip x₀ hmode
    (Y v) (Q v) hQA (hY v hv) (hQ v hv) s x
  dsimp only at hM
  obtain ⟨_,hJ,hH,_,_,hSym,_,hMaterial⟩:=hM
  have hvec:=material_vec (ι:=ι⊕ι) (κ:=ι) H J hflat M r p (hH.differentiable one_ne_zero)
    (hJ.differentiable one_ne_zero) hSym (hMaterial h p)
  have he(w:D):(B w).comp (C w)=r • ((H w).comp (hflat.adjoint.comp (J w).adjoint)):=
    (center_factor hk ha hr hr1 (hT v hv).2.2 hU hsc hLip x₀ hmode
      (Y v) (Q v) hQA (hY v hv) (hQ v hv) x s w hflat).1
  let U₀:=fun (i:ι⊕ι) w=>((H w).comp (hflat.adjoint.comp (J w).adjoint)) (basisDir i)
  let Adj:((D→L[ℝ]D))→L[ℝ](D→L[ℝ]D):=
    (ContinuousLinearMap.adjoint (𝕜:=ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hDif(i:ι⊕ι):DifferentiableAt ℝ (U₀ i) p:=
    ((hH.differentiable one_ne_zero).clm_comp
      ((differentiable_const _).clm_comp (Adj.differentiable.comp (hJ.differentiable one_ne_zero)))).differentiableAt.clm_apply
        (differentiableAt_const _)
  have hcol:(fun i w=>B w (C w (basisDir i)))=(fun i w=>r • U₀ i w):=by
    funext i w
    exact congrArg (fun L:D→L[ℝ]E=>L (basisDir i)) (he w)
  rw [hvec,hcol]
  simpa only [zero_smul,add_zero] using
    (vectorDiv_linear U₀ U₀ p r 0 hDif hDif).symm

end
end ColdStartV13.VisitGaussianHorizontalPrefixBC
#print axioms ColdStartV13.VisitGaussianHorizontalPrefixBC.collinear_skew
#print axioms ColdStartV13.VisitGaussianHorizontalPrefixBC.actual_skew_zero
#print axioms ColdStartV13.VisitGaussianHorizontalPrefixBC.actual
