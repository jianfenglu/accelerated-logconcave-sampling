import ColdStartV13.V13SignedAngularOriginalSkew
import ColdStartV13.V13SignedAngularFiberContinuity
import ColdStartV13.RegSpaceJointContinuity
import ColdStartV13.ImplicitRowKernelBlocks
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.V13GainPhysicalSolution ColdStartV13.GainFieldLipschitz
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.CurvatureBridge ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceJointContinuity
open ColdStartV13.HeatMomentJoint ColdStartV13.GainPath ColdStartV13.GainCenterField
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowKernelBlocks ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.SignedAngularScheduleScale ColdStartV13.SignedAngularTangentBank
open ColdStartV13.SignedAngularCanonicalInverse ColdStartV13.SignedAngularFlatLaw
open ColdStartV13.SignedAngularOriginalSkew ColdStartV13.SignedAngularFlattenMaterial
open ColdStartV13.SignedAngularPairBochner ColdStartV13.SignedAngularFiberContinuity ColdStartV13.SignedAngularSkewNorm
namespace ColdStartV13.SignedAngularPathRegularity
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "D" => V (ι⊕ι)
local notation "X" => E×W
local notation "Path" => C(UnitInterval,E)

def obsPath (r t θ:ℝ) (Q:W→Path) (w:W):C(UnitInterval,W):=
  ContinuousLinearMap.const (R:=ℝ) UnitInterval w-r •
    (mapPath (ContinuousLinearMap.inl ℝ E E) (prefixCLM (slope t θ false) (slope_integrable t θ false) (Q w))+
     mapPath (ContinuousLinearMap.inr ℝ E E) (prefixCLM (slope t θ true) (slope_integrable t θ true) (Q w)))

omit [DecidableEq ι] in
theorem obsPath_eq (r t θ:ℝ) (Q:W→Path) (w:W) (u:UnitInterval):
    obsPath r t θ Q w u=obs r t θ w.1 w.2 (Q w) u:=by
  simp only [obsPath,obs,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,
    mapPath_eval,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply]
  apply Prod.ext <;> simp [Prod.smul_mk]

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
theorem obsPath_C2 (r t θ:ℝ) (Q:W→Path) (hQ:ContDiff ℝ 2 Q):
    ContDiff ℝ 2 (obsPath r t θ Q):=by
  let L₁ : Path→L[ℝ] C(UnitInterval,W) := mapPath (ContinuousLinearMap.inl ℝ E E) ∘SL prefixCLM (slope t θ false) (slope_integrable t θ false)
  let L₂ : Path→L[ℝ] C(UnitInterval,W) := mapPath (ContinuousLinearMap.inr ℝ E E) ∘SL prefixCLM (slope t θ true) (slope_integrable t θ true)
  let C : W→L[ℝ]C(UnitInterval,W):=ContinuousLinearMap.const (R:=ℝ) UnitInterval
  have h₁:ContDiff ℝ 2 (fun p:W=>L₁ (Q p)):=L₁.contDiff.comp hQ
  have h₂:ContDiff ℝ 2 (fun p:W=>L₂ (Q p)):=L₂.contDiff.comp hQ
  exact C.contDiff.sub ((h₁.add h₂).const_smul r)

omit [DecidableEq ι] in
set_option maxHeartbeats 1250000 in
/-- The literal pulled-back skew matrix on either signed leg has jointly
continuous values and noise derivatives, including the shared midpoint.
This discharges compact time integrability of its Gaussian divergence. -/
theorem path_skew_C1 {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hd:t^2+θ^2<1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (Y Q:X→Path) (hQC:ContDiff ℝ 2 Q)
    (hY:∀p,Y p=affine r t θ (packed p.1 p.2.1 p.2.2)+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (x:E) (ψ:ℝ) (d:Gain) :
    FiberC1 (pathK (scaledPotential U a) r t θ ψ Q x d):=by
  let F:=scaledPotential U a
  let g:=fun u:UnitInterval=>(orderedGain t θ false u,orderedGain t θ true u)
  let O:=fun u (w:W)=>observe r t θ Q u (x,w)
  let T:=fun w:W=>Q (x,w)
  have hTC:ContDiff ℝ 2 T:=hQC.comp (contDiff_const.prodMk contDiff_id)
  have hObsC:ContDiff ℝ 2 (obsPath r t θ T):=obsPath_C2 r t θ T hTC
  have hDo:FiberC1 (fun u p=>fderiv ℝ (O u) p):=by
    have h':(fun u w=>obsPath r t θ T w u)=O:=by
      funext u w
      exact obsPath_eq r t θ T w u
    rw [←h']
    exact FiberC1.curryEval hObsC
  have hInv(u:UnitInterval)(w:W):(fderiv ℝ (O u) w).IsInvertible:=by
    have h:=ordered_noise_inverse hk ha hr hr1 hU hsc hLip x₀ hmode hd x
      (fun w=>Y (x,w)) T (fun w=>hY _) (fun w=>hQ _) u
    exact ⟨(LinearEquiv.ofBijective _ (h.2 w).2).toContinuousLinearEquiv,rfl⟩
  have hIF:=hDo.inverse hInv
  have hSplit:FiberC1 (fun (_:UnitInterval) (p:D)=>split ι p):=
    FiberC1.spatialOnly _ (unflatten ι).contDiff
  have hIFlat:=hSplit.comp hIF
  let Ll:=fun (_:UnitInterval) (_:D)=>flatten ι
  let Lr:=fun (_:UnitInterval) (_:D)=>unflatten ι
  have hLl:FiberC1 Ll:=FiberC1.pathOnly _ continuous_const
  have hLr:FiberC1 Lr:=FiberC1.pathOnly _ continuous_const
  let J:=fun u p=>(flatten ι).comp ((fderiv ℝ (O u) (split ι p)).inverse.comp (unflatten ι))
  have hJ:FiberC1 J:=hLl.clmComp (hIFlat.clmComp hLr)
  have hZ:=scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let G:=fun q:ℝ×E=>posteriorForce F q.1 q.2
  let G₁:=fun q:ℝ×E=>(fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hS:IsOpen (positiveVariance E):=isOpen_lt continuous_const continuous_fst
  have hG:ContDiffOn ℝ 2 G (positiveVariance E):=posteriorForce_joint_contDiffOn F hZ 2
  have hG₁:ContDiffOn ℝ 1 G₁ (positiveVariance E):=
    (hG.fderiv_of_isOpen (m:=1) hS (by norm_num)).clm_comp contDiffOn_const
  have hGC (q:ℝ×E)(hq:q∈positiveVariance E):
      fderiv ℝ (posteriorForce F q.1) q.2=G₁ q:=by
    have h₁:HasFDerivAt (fun y:E=>(q.1,y)) (ContinuousLinearMap.inr ℝ ℝ E) q.2:=
      hasFDerivAt_prodMk_right q.1 q.2
    have h₂:=((hG.contDiffAt (hS.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt.comp q.2 h₁
    exact h₂.fderiv
  let R:=fun p:D=>Y (x,split ι p)
  have hRC:ContDiff ℝ 1 R:=by
    have hF:ContDiff ℝ 1 (fun p:D=>packed x (split ι p).1 (split ι p).2):=
      ((ColdStartV13.SignedAngularCenterColumn.packL (ι:=ι)).contDiff).comp
        (contDiff_const.prodMk (unflatten ι).contDiff)
    have hB:ContDiff ℝ 1 (fun p:D=>Q (x,split ι p)):=
      (hTC.of_le (by norm_num)).comp (unflatten ι).contDiff
    have he:R=(fun p:D=>affine r t θ (packed x (split ι p).1 (split ι p).2)+orderedOp r t θ (Q (x,split ι p))):=
      funext fun p=>hY _
    rw [he]
    let L:ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)→L[ℝ]Path:=
      gainAffinePath r (orderedGain t θ)
    have hL:ContDiff ℝ 1 (fun p:D=>affine r t θ (packed x (split ι p).1 (split ι p).2)):=L.contDiff.comp hF
    let B₀:Path→L[ℝ]Path:=orderedOp r t θ
    have hb':ContDiff ℝ 1 (fun p:D=>orderedOp r t θ (Q (x,split ι p))):=B₀.contDiff.comp hB
    exact hL.add hb'
  have hW:FiberC1 (fun u (_:D)=>width r t θ u):=FiberC1.pathOnly _ (width r t θ).continuous
  have hXY:=hW.prodMk (FiberC1.continuousFun R hRC)
  have hPos (p:UnitInterval×D):(width r t θ p.1,R p.2 p.1)∈positiveVariance E:=
    (width_bounds hr hr1 hd p.1).1.trans_le (width_bounds hr hr1 hd p.1).2.1
  have hH₁:=hXY.postOn G₁ hS hG₁ hPos
  have hWidth(u:UnitInterval):r*radius (g u)=width r t θ u:=by
    unfold radius
    change r*Real.sqrt (1-((g u).1^2+(g u).2^2))=r*Real.sqrt (1-(g u).1^2-(g u).2^2)
    rw [sub_add_eq_sub_sub]
  have hCenter(u:UnitInterval)(p:D):liftedCenter r (g u) (r • x,O u (split ι p))=R p u:=by
    have he:=center_of_obs r t θ x (split ι p).1 (split ι p).2 (Y (x,split ι p)) (Q (x,split ι p)) (hY (x,split ι p)) u
    change liftedCenter r (g u) (r • x,O u (split ι p))=Y (x,split ι p) u
    rw [he]
    change (liftedCenter r (g u)) (r • x,O u (split ι p)) =
      r • x+r • ((g u).1 • (O u (split ι p)).1+(g u).2 • (O u (split ι p)).2)
    simp only [liftedCenter,centerLinear,add_apply,ContinuousLinearMap.comp_apply,_root_.smul_apply,
      smul_add,smul_smul]
    rfl
  let H:=fun u p=>fderiv ℝ (posteriorForce F (r*radius (g u))) (liftedCenter r (g u) (r • x,O u (split ι p)))
  have hhH:H=(fun u p=>G₁ (width r t θ u,R p u)):=by
    funext u p
    dsimp only [H]
    rw [hWidth,hCenter]
    exact hGC (width r t θ u,R p u) (hPos (u,p))
  have hH:FiberC1 H:=by
    rw [hhH]
    exact hH₁
  let h:=fun u (_:D)=>(flatten ι).comp (gainBank (tangent ψ u))
  let d₀:=fun (_:UnitInterval) (_:D)=>(flatten ι).comp (gainBank d)
  have ht:Continuous (tangent ψ):=continuous_const.prodMk (continuous_const.mul
    ((continuous_const.mul continuous_subtype_val).min continuous_const))
  have hh:FiberC1 h:=FiberC1.pathOnly _ ((continuous_const.clm_comp (gainBank.continuous.comp ht)))
  have hd₀:FiberC1 d₀:=FiberC1.pathOnly _ continuous_const
  let Ad₁:(E→L[ℝ]D)→L[ℝ](D→L[ℝ]E):=
    (ContinuousLinearMap.adjoint (𝕜:=ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let Ad₂:(D→L[ℝ]D)→L[ℝ](D→L[ℝ]D):=
    (ContinuousLinearMap.adjoint (𝕜:=ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  exact hJ.clmComp ((((hh.clmComp hH).clmComp (hd₀.post Ad₁)).sub
    ((hd₀.clmComp hH).clmComp (hh.post Ad₁))).clmComp (hJ.post Ad₂))
end
end ColdStartV13.SignedAngularPathRegularity
#print axioms ColdStartV13.SignedAngularPathRegularity.path_skew_C1

