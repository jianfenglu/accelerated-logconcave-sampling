import ColdStartV13.V13SignedAngularMaterialTools
import ColdStartV13.V13SignedAngularAdjointRegularity
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainCenterField
open ColdStartV13.GainWeakTime ColdStartV13.GainFlowJoint ColdStartV13.GainFieldLipschitz
open ColdStartV13.GaussianObservationTwo ColdStartV13.GaussianConvolution
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ForceContinuity
open ColdStartV13.GainActualForwardClock
open ColdStartV13.GaussianSobolev ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.SignedAngularMaterialIntegral ColdStartV13.SignedAngularCovariantAdjoint
open ColdStartV13.SignedAngularPrescribedGain ColdStartV13.SignedAngularReferenceVariation
namespace ColdStartV13.SignedAngularMaterialLaw
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local notation "W" => E×E

def physicalDrift (r:ℝ) (h:Gain) (q:E):W :=
  (h.1 • (-r • q),h.2 • (-r • q))

set_option maxHeartbeats 220000 in
theorem pair_readout_smooth {U:E→ℝ} {κ a r:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (x:E) (p:Gain×W) (hp:p.1∈disk) :
    let F:=scaledPotential U a
    ContDiffAt ℝ 1 (fun q:Gain×W=>pairForce (gibbs F) F r x q.1 q.2) p := by
  intro F
  let L:=fun q:Gain×W=>(r*radius q.1,x+r • (q.1.1 • q.2.1+q.1.2 • q.2.2))
  have hρ:0<1-(p.1.1^2+p.1.2^2):=sub_pos.mpr hp
  have hL1:ContDiffAt ℝ 1 (fun q:Gain×W=>r*radius q.1) p:=by
    unfold radius
    exact contDiffAt_const.mul ((show ContDiffAt ℝ 1 (fun q:Gain×W=>1-(q.1.1^2+q.1.2^2)) p by fun_prop).sqrt hρ.ne')
  have hL2:ContDiffAt ℝ 1 (fun q:Gain×W=>x+r • (q.1.1 • q.2.1+q.1.2 • q.2.2)) p:=by fun_prop
  have hL:ContDiffAt ℝ 1 L p:=hL1.prodMk hL2
  have hs:0<(L p).1:=mul_pos hr (Real.sqrt_pos.mpr hρ)
  have hJ:=actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hov: IsOpen (Ioi (0:ℝ) ×ˢ (univ:Set E)):=isOpen_Ioi.prod isOpen_univ
  have hcp := (hJ.contDiffAt (hov.mem_nhds ⟨hs,trivial⟩)).comp p hL
  exact hcp

set_option maxHeartbeats 300000 in
theorem reference_joint_continuous {U:E→ℝ} {κ a r b:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (x:E)
    (G:ℝ→Gain) (hG:ContDiff ℝ 1 G) (hb:0<b) (hGd:∀s∈Set.Icc (-b) b,G s∈disk)
    (Φ:ℝ→W≃W)
    (hΦ:∀w,Φ (-b) w=w ∧ ∀s∈Set.Icc (-b) b,
      HasDerivWithinAt (fun t=>Φ t w)
        (actualVelocity (gibbs (scaledPotential U a)) (scaledPotential U a) r x G s (Φ s w))
        (Set.Icc (-b) b) s):
    ContinuousOn (fun p:ℝ×W=>Φ p.1 p.2) (Ioo (-b) b ×ˢ univ) :=by
  let F:=scaledPotential U a
  let μ:=gibbs F
  let a₀:NNReal:=⟨a,ha.le⟩
  have hb':-b<b:=by linarith
  obtain ⟨Y,_,hY,_,_,_,_,_,hYC⟩:=v13_gain_flow_jointC1 hk ha hr hr1 hU hsc hLip x₀ hmode x G hG hb' hGd
  let f:=fun s=>actualVelocity μ F r x G s
  have hDg:Continuous (deriv G):=by
    have hh:=(contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using hh.clm_apply (continuous_const (y:=(1:ℝ)))
  obtain ⟨m,_,hm⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb'.le) hDg.nnnorm.continuousOn
  let K:NNReal:=2*‖r‖₊^2*a₀*‖deriv G m‖₊
  have hK(s:ℝ)(hs:s∈Set.Icc (-b) b):LipschitzWith K (f s):=
    (v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x (hGd s hs) (deriv G s)).weaken
    (mul_le_mul_of_nonneg_left (hm hs) zero_le)
  have hYΦ(w:W)(s:ℝ)(hs:s∈Set.Icc (-b) b):Φ s w=Y w s:=
    forward_paths_agree f hK (fun p t=>Φ t p) Y
      (fun p=>⟨(hΦ p).1,(hY p).1⟩) (fun p=>(hΦ p).2) (fun p=>(hY p).2) w hs
  exact hYC.continuousOn.congr (fun p hp=>hYΦ p.2 p.1 (Ioo_subset_Icc_self hp.1))

set_option maxHeartbeats 1200000 in
/-- (variation) in arbitrary continuations of the true signed gain:
the material force derivative has the genuine inverse-coordinate
Gaussian adjoint. Only the instantaneous tangent appears. -/
theorem material_law {U:E→ℝ} {κ a r:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (x:E) (g h:Gain) (hg:g∈disk)
    (O:W≃ₜW) (hO:ContDiff ℝ 1 O.symm)
    (hlaw:Measure.map O ((stdGaussian E).prod (stdGaussian E))=(pairObservationJoint (gibbs (scaledPotential U a)) x r g.1 g.2).fst)
    (ψ:W→ℝ) (hψ:ContDiff ℝ 1 ψ) (hψs:HasCompactSupport ψ) (v:E) :
    let F:=scaledPotential U a
    let μ:=gibbs F
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let P:=fun p:Gain×W=>pairForce μ F r x p.1 p.2
    (∫ w,ψ w*inner ℝ (fderiv ℝ P (g,O w) (h,physicalDrift r h (P (g,O w)))) v ∂Γ)=
      ∫w,fderiv ℝ ψ w (pull O (fun y=>-(centerJacobian μ r g h (x,y) v)) w) ∂Γ := by
  intro F μ Γ P
  let a₀:NNReal:=⟨a,ha.le⟩
  have hFL:=lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hZ:=scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  obtain ⟨b,hb,G,hG,hGd,h₀,hg₀,hh₀⟩:=path_through g h hg
  let I:=Ioo (-b) b
  have hb₀ : 0 ∈ I := ⟨neg_lt_zero.mpr hb,hb⟩
  have hb' : -b < b := by linarith
  obtain ⟨Φ,hΦ,hΦi,hweak⟩:=reference_with_law hk ha hr hr1 hU hsc hLip x₀ hmode G hG hb' hGd h₀ x
  let f:=fun s=>actualVelocity μ F r x G s
  have hDg:Continuous (deriv G):=by
    have hh:=(contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using hh.clm_apply (continuous_const (y:=(1:ℝ)))
  have hΦC := reference_joint_continuous hk ha hr hr1 hU hsc hLip x₀ hmode x G hG hb hGd Φ hΦ
  let A:=fun p:ℝ×W=>(G p.1,Φ p.1 p.2)
  have hA:ContinuousOn A (I ×ˢ univ):=(hG.continuous.comp continuous_fst).continuousOn.prodMk hΦC
  let D:=fun p:ℝ×W=>(deriv G p.1,f p.1 (Φ p.1 p.2))
  have hDf:ContinuousOn (fun q:ℝ×W=>f q.1 q.2) (I ×ˢ univ):=fun q hq=>
    (gainField_continuousAt μ hFL hr x G hG q (hGd q.1 (Ioo_subset_Icc_self hq.1))).continuousWithinAt
  have hD:ContinuousOn D (I ×ˢ univ):=(hDg.comp continuous_fst).continuousOn.prodMk
    (hDf.comp (continuous_fst.continuousOn.prodMk hΦC) (fun q hq=>⟨hq.1,trivial⟩))
  have hAD(s:ℝ)(hs:s∈I)(w:W):HasDerivAt (fun t=>A (t,w)) (D (s,w)) s :=
    ((hG.differentiable one_ne_zero s).hasDerivAt).prodMk
      (((hΦ w).2 s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  let e : W≃ₜW := ⟨Φ 0,(hΦi 0 (Ioo_subset_Icc_self hb₀)).1.continuous,
    (hΦi 0 (Ioo_subset_Icc_self hb₀)).2.1.continuous⟩
  have heMap:Measure.map e Γ=Measure.map O Γ:=by
    rw [hlaw]
    change Measure.map (Φ 0) Γ=(pairObservationJoint μ x r g.1 g.2).fst
    simpa only [hg₀] using (hΦi 0 (Ioo_subset_Icc_self hb₀)).2.2
  let T:=fun y:W=>inner ℝ (fderiv ℝ P (g,y) (h,physicalDrift r h (P (g,y)))) v
  let V:=fun y:W=>-(centerJacobian μ r g h (x,y) v)
  apply chart_transfer Γ e O (hΦi 0 (Ioo_subset_Icc_self hb₀)).1
    (hΦi 0 (Ioo_subset_Icc_self hb₀)).2.1 hO heMap T V _ ψ hψ hψs
  intro ϕ₀ hϕ₀ hϕ₀s
  have hd := compact_material Γ isOpen_Ioo A P D hA hD
    (fun q hq=>pair_readout_smooth hk ha hr hU hsc hLip x₀ hmode x (A q) (hGd q.1 (Ioo_subset_Icc_self hq))) hAD ϕ₀ hϕ₀.continuous hϕ₀s v 0 hb₀
  have hh :=hweak 0 hb₀ ϕ₀ hϕ₀ hϕ₀s v
  have heq:=hd.unique hh
  have he0:(e:W→W)=(Φ 0:W→W):=rfl
  have hei:(e.symm:W→W)=((Φ 0).symm:W→W):=rfl
  unfold T V pull
  rw [he0,hei]
  simpa only [A,D,f,hg₀,hh₀,actualVelocity,physicalDrift,map_neg,F,μ,Γ,P] using heq
end
end ColdStartV13.SignedAngularMaterialLaw
#print axioms ColdStartV13.SignedAngularMaterialLaw.material_law

