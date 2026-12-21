import ColdStartV13.V13SignedAngularCenterColumn
import ColdStartV13.GainWeakDivergence

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal
set_option maxHeartbeats 900000
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowGainKernel ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceGainAffineBudget
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularOrderedLaw
open ColdStartV13.SignedAngularCanonicalInverse ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularJointSeeds
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.CurvatureBridge ColdStartV13.GainPath ColdStartV13.GainCenterField
open ColdStartV13.ForceContinuity ColdStartV13.ForceMixing ColdStartV13.GaussianConvolution
open ColdStartV13.GainActualForwardClock ColdStartV13.GainFieldLipschitz
open ColdStartV13.GainCenterFamily ColdStartV13.GainCenterLaw ColdStartV13.GainCenterWeak
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GainBackward ColdStartV13.GainWeakDivergence
open private ColdStartV13.SignedAngularSource.actual_norm_le from ColdStartV13.V13SignedAngularSource
namespace ColdStartV13.SignedAngularPhysicalAdjoint
noncomputable section
section Pair
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
open InnerProductSpace
private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup ((E×E)→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedAddCommGroup (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace

theorem center_pair_of_exact_law {U:E→ℝ} {κ a r:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (G:Gain) (hg:G∈disk)
    (O:State E→E×E) (hOC:ContDiff ℝ 1 O) {K:NNReal} (hL:LipschitzWith K O)
    (hPush:∀y,Measure.map (fun z=>O (y,z)) ((stdGaussian E).prod (stdGaussian E))=
      (pairObservationJoint (gibbs (scaledPotential U a)) y r G.1 G.2).fst)
    (x h:E) (φ:E×E→ℝ) (hφ:ContDiff ℝ 1 φ) (hφs:HasCompactSupport φ) :
    let F:=scaledPotential U a
    let μ:=gibbs F
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    (∫ z,fderiv ℝ (fun y=>φ (O (y,z))) x h ∂Γ)=
      ∫ z,φ z*inner ℝ (meanForce μ F r x-pairForce μ F r x G z) h
        ∂(pairObservationJoint μ x r G.1 G.2).fst := by
  intro F μ Γ
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hFF : ContDiff ℝ 1 F := by
    have hh : ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) :=
      ContinuousLinearMap.contDiff _
    exact hU.comp hh
  have hFL : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  obtain ⟨C,hC⟩ := (contDiff_one_iff_fderiv.mp hφ).2.norm.bddAbove_range_of_hasCompactSupport
    (HasCompactSupport.fderiv ℝ hφs).norm
  let K : ℝ≥0 := ⟨max 0 C,le_max_left ..⟩
  have hK : LipschitzWith K φ := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hφ.differentiable (by norm_num))
    intro y
    exact (hC (mem_range_self y)).trans (le_max_right ..)
  obtain ⟨B,hB⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hφs.norm
  let f := φ ∘ fun p : State E => O p
  have hf := hφ.comp hOC
  have hLf := hK.comp hL
  have hBf (p : State E) : ‖f p‖ ≤ B := hB (mem_range_self (O p))
  have hder := integrate_slice_derivative Γ f hf hLf B hBf x
  let ν := fun y => (pairObservationJoint μ y r G.1 G.2).fst
  let S := fun y z => meanForce μ F r y-pairForce μ F r y G z
  have hν := pair_gain_expectation_hasFDerivAt hFF hFL hZ hr (hg) x φ hφ.continuous hφs
  have hν' : HasFDerivAt (fun y => ∫ z, φ z ∂ν y)
      (∫ z, φ z • (toDual ℝ E) (S x z) ∂ν x) x := by
    simpa only [ν,S,pairForce,radius_eq_scale] using hν
  have hEq (y : E) : (∫ z, φ z ∂ν y) = ∫ z, f (y,z) ∂Γ := by
    change (∫ z, φ z ∂(pairObservationJoint (gibbs (scaledPotential U a)) y r G.1 G.2).fst) = _
    rw [← hPush y]
    have hYt : Continuous (fun z => O (y,z)) :=
      (hOC.continuous).comp (continuous_const.prodMk continuous_id)
    exact integral_map hYt.measurable.aemeasurable hφ.continuous.stronglyMeasurable.aestronglyMeasurable
  have h' := hder.1.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)
  have hD := h'.unique hν'
  have hI1 := (ContinuousLinearMap.apply ℝ ℝ h).integral_comp_comm hder.2
  have hIν (z : E×E) : ContinuousAt (S x) z := by
    let j : E×E → Gain×(E×E) := fun w => (G,w)
    have hj : ContinuousAt j z := (continuous_const.prodMk continuous_id).continuousAt
    have hq : ContinuousAt (fun w : Gain×(E×E) => pairForce μ F r x w.1 w.2) (j z) :=
      pairForce_continuousAt μ hFL hr x (G,z) (hg)
    exact continuousAt_const.sub (hq.comp hj)
  have hνprob : IsProbabilityMeasure (ν x) := by
    have : IsProbabilityMeasure (pairObservationJoint μ x r G.1 G.2) :=
      pairObservation_probability μ x hr G.1 G.2
    infer_instance
  let : IsProbabilityMeasure (ν x) := hνprob
  have hCS : Continuous (fun z => φ z • (toDual ℝ E) (S x z)) :=
    hφ.continuous.smul ((toDual ℝ E).continuous.comp (continuous_iff_continuousAt.mpr hIν))
  have hI2 : Integrable (fun z => φ z • (toDual ℝ E) (S x z)) (ν x) :=
    hCS.integrable_of_hasCompactSupport hφs.smul_right
  have hI := (ContinuousLinearMap.apply ℝ ℝ h).integral_comp_comm hI2
  rw [← hD] at hI
  change (∫ z, (φ z • (toDual ℝ E) (S x z)) h ∂ν x) = _ at hI
  simp only [smul_apply,smul_eq_mul,toDual_apply_apply] at hI
  change (∫ z, (fderiv ℝ (fun y => f (y,z)) x) h ∂Γ) =
    ∫ z, φ z * inner ℝ (S x z) h ∂ν x
  exact hI1.trans hI.symm


theorem inverse_regular {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [CompleteSpace W] (Φ:W≃W) (hΦ:ContDiff ℝ 1 Φ)
    (hD:∀z,Function.Bijective (fderiv ℝ Φ z)) :
    ContDiff ℝ 1 Φ.symm ∧ ∀z,fderiv ℝ Φ.symm (Φ z)=(fderiv ℝ Φ z).inverse := by
  let e:=fun _:ℝ=>Φ
  have hE : ContDiffOn ℝ 1 (fun p:ℝ×W=>e p.1 p.2) (univ ×ˢ univ) :=
    (hΦ.comp contDiff_snd).contDiffOn
  have hJ (t:ℝ) (_:t∈(univ:Set ℝ)) (z:W) : ∃B:W→L[ℝ]W,HasFDerivAt (e t) B z ∧ Function.Injective B :=
    ⟨_,(hΦ.differentiable one_ne_zero z).hasFDerivAt,(hD z).1⟩
  have hh:=inverse_family_contDiffOn univ isOpen_univ e hE hJ
  have hI : ContDiff ℝ 1 Φ.symm := contDiffOn_univ.mp (hh.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn
    (show MapsTo (fun z:W=>((0:ℝ),z)) univ (univ ×ˢ univ) from fun _ _=>⟨trivial,trivial⟩))
  refine ⟨hI,fun z=>?_⟩
  let B:=fderiv ℝ Φ z
  have hB:B.IsInvertible:=⟨(LinearEquiv.ofBijective B.toLinearMap (hD z)).toContinuousLinearEquiv,rfl⟩
  have hC:= (hI.differentiable one_ne_zero (Φ z)).hasFDerivAt.comp z (hΦ.differentiable one_ne_zero z).hasFDerivAt
  rw [show (Φ.symm ∘ Φ)=id from funext Φ.symm_apply_apply] at hC
  have he: ContinuousLinearMap.id ℝ W=(fderiv ℝ Φ.symm (Φ z)).comp B := by
    simpa only [fderiv_id] using hC.fderiv
  apply ContinuousLinearMap.ext
  intro v
  have hv:=congrArg (fun M:W→L[ℝ]W=>M (B.inverse v)) he
  simp only [ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,hB.self_apply_inverse] at hv
  exact hv.symm
/-- Physical weak divergence for an exact-law C¹ observation chart.
The field uses the inverse of its actual Gaussian derivative, not an
independently selected endpoint or a conditional expectation. -/
theorem calibrated_law_adjoint {U:E→ℝ} {κ a r:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (G:Gain) (hg:G∈disk)
    (O:State E→E×E) (hC:ContDiff ℝ 1 O) {K:NNReal} (hL:LipschitzWith K O)
    (hPush:∀y,Measure.map (fun z=>O (y,z)) ((stdGaussian E).prod (stdGaussian E))=
      (pairObservationJoint (gibbs (scaledPotential U a)) y r G.1 G.2).fst)
    (x:E) (hbij:Function.Bijective (fun z=>O (x,z)))
    (hD:∀z,Function.Bijective (fderiv ℝ (fun w=>O (x,w)) z))
    (ψ:E×E→ℝ) (hψ:ContDiff ℝ 1 ψ) (hψs:HasCompactSupport ψ) (v:E) :
    let F:=scaledPotential U a
    let μ:=gibbs F
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let M:=fun z=>-((fderiv ℝ (fun w=>O (x,w)) z).inverse.comp (fderiv ℝ (fun y=>O (y,z)) x))
    (∫ z,ψ z*inner ℝ (pairForce μ F r x G (O (x,z))-meanForce μ F r x) v ∂Γ)=
      ∫ z,fderiv ℝ ψ z (M z v) ∂Γ := by
  intro F μ Γ M
  let Φ : (E×E)≃(E×E):=Equiv.ofBijective (fun z=>O (x,z)) hbij
  have hΦ : ContDiff ℝ 1 Φ := hC.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hI,hIE⟩:=inverse_regular Φ hΦ hD
  let S:=fun z=>meanForce μ F r x-pairForce μ F r x G z
  have hF : ContDiff ℝ 1 F := by
    have hh : ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) :=
      ContinuousLinearMap.contDiff _
    exact hU.comp hh
  let a₀:NNReal:=⟨a,ha.le⟩
  have hFL:LipschitzWith a₀ (gradient F):=lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  have hZ:=scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
    hsc hU.continuous x₀ hmode)
  let :IsProbabilityMeasure μ:=gibbs_probability hZ
  have hS:Continuous S := continuous_iff_continuousAt.mpr fun z=>continuousAt_const.sub
    ((pairForce_continuousAt μ hFL hr x (G,z) hg).comp
      (continuous_const.prodMk continuous_id).continuousAt)
  have h := weak_divergence_of_center_pairing Γ O x Φ hΦ (fun _=>rfl) hI hC S hS
    (fun v φ hc hs=>by
      change _=∫ z,φ z * inner ℝ (S z) v ∂Measure.map (fun z=>O (x,z)) Γ
      rw [hPush x]
      exact center_pair_of_exact_law hk ha hr hU hsc hLip x₀ hmode G hg O hC hL hPush x v φ hc hs)
    ψ hψ hψs v
  change (∫ z,ψ z * inner ℝ (-S (Φ z)) v ∂Γ) =
    ∫ z,fderiv ℝ ψ z ((-((fderiv ℝ Φ.symm (Φ z)).comp (fderiv ℝ (fun u=>O (u,z)) x))) v) ∂Γ at h
  simp_rw [hIE] at h
  have hΦfun : (Φ : E×E→E×E) = fun z=>O (x,z) := rfl
  simpa only [S,neg_sub,hΦfun,M] using h

end Pair

section Actual
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "W" => E × E
local notation "X" => E × (E × E)
local notation "Path" => C(UnitInterval,E)

theorem ordered_joint_lipschitz {F:E→ℝ} {a:NNReal} {r t θ:ℝ}
    (hr:0<r) (hr1:r≤1) (hd:t^2+θ^2<1) (hsmall:(a:ℝ)*3≤1/8)
    (hF:∀b,0<b→b≤1→LipschitzWith a (posteriorForce F b))
    (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ (packed p.1 p.2.1 p.2.2)+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce F (width r t θ u) (Y p u)) (u:UnitInterval) :
    ∃ K:NNReal,LipschitzWith K (observe r t θ Q u) := by
  let A : X→L[ℝ]Path := (gainAffinePath r (orderedGain t θ)).comp packL
  let M:=orderedOp (ι:=ι) r t θ
  have hdQ (p q:X) : ‖Q p-Q q‖≤(a:ℝ)*‖Y p-Y q‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro s
    have hb:=width_bounds hr hr1 hd s
    simp only [ContinuousMap.sub_apply,hQ]
    exact ((hF _ (hb.1.trans_le hb.2.1) hb.2.2).norm_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left ((Y p-Y q).norm_coe_le_norm s) a.coe_nonneg)
  have hM : ‖M‖ ≤ 3 := by exact_mod_cast ColdStartV13.SignedAngularSource.actual_norm_le (ι:=ι) hr hr1 hd
  have hbound (p q:X) : ‖Y p-Y q‖≤2*‖A‖*‖p-q‖ := by
    have he : Y p-Y q=A (p-q)+M (Q p-Q q) := by
      rw [map_sub,map_sub,hY,hY]
      change (A p + M (Q p)) - (A q + M (Q q)) = _
      abel
    have h₁:=norm_add_le (A (p-q)) (M (Q p-Q q))
    rw [←he] at h₁
    have h₂:‖M (Q p-Q q)‖≤3*((a:ℝ)*‖Y p-Y q‖):=
      (M.le_opNorm _).trans (mul_le_mul hM (hdQ p q) (norm_nonneg _) (by norm_num))
    nlinarith [A.le_opNorm (p-q),mul_le_mul_of_nonneg_right hsmall (norm_nonneg (Y p-Y q)),norm_nonneg (Y p-Y q)]
  have hQL : LipschitzWith (a*2*‖A‖₊) Q := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simp only [dist_eq_norm,NNReal.coe_mul,NNReal.coe_ofNat,coe_nnnorm]
    exact (hdQ p q).trans ((mul_le_mul_of_nonneg_left (hbound p q) a.coe_nonneg).trans_eq (by ring))
  let L:=fun j:Bool=>(r • (ContinuousMap.evalCLM ℝ u : Path→L[ℝ]E)).comp
    (prefixCLM (slope t θ j) (slope_integrable t θ j))
  have hL(j:Bool):LipschitzWith _ (fun q:X=>L j (Q q)):=(L j).lipschitzWith.comp hQL
  exact ⟨_,((LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).sub (hL false)).prodMk
    ((LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).sub (hL true))⟩
/-- Actual signed endpoint version of (variation), for original Gaussian
noise tests. The base variable of O below is the unscaled physical x;
the original force rows are in x/r coordinates. -/
theorem ordered_endpoint_adjoint {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hd:t^2+θ^2<1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (Y Q:X→Path) (hQC:ContDiff ℝ 1 Q)
    (hY:∀p,Y p=affine r t θ (packed p.1 p.2.1 p.2.2)+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (x:E) (ψ:W→ℝ) (hψ:ContDiff ℝ 1 ψ) (hψs:HasCompactSupport ψ) (v:E) :
    let F:=scaledPotential U a
    let u:UnitInterval:=⟨1,by norm_num⟩
    let O:=fun p:X=>observe r t θ Q u (r⁻¹ • p.1,p.2)
    let M:=fun z=>-((fderiv ℝ (fun w=>O (x,w)) z).inverse.comp (fderiv ℝ (fun y=>O (y,z)) x))
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    (∫ z,ψ z*inner ℝ (Q (r⁻¹ • x,z) u-posteriorForce F r x) v ∂Γ)=
      ∫ z,fderiv ℝ ψ z (M z v) ∂Γ := by
  intro F u O M Γ
  let μ:=gibbs F
  let a₀:NNReal:=⟨a,ha.le⟩
  have hF : ContDiff ℝ 1 F := by
    have hh : ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) :=
      ContinuousLinearMap.contDiff _
    exact hU.comp hh
  have hGrad:LipschitzWith a₀ (gradient F):=lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  have hInt:=scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
    hsc hU.continuous x₀ hmode)
  have hEq {b:ℝ} (hb:0<b) (y:E) :meanForce μ F b y=posteriorForce F b y:=
    meanForce_eq_gradient_smoothed hF hGrad hInt hb y
  have hForce (q:ℝ) (hq:0<q) (hqr:q≤1) : LipschitzWith a₀ (posteriorForce F q) := by
    rw [←funext (hEq hq)]
    exact actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq hqr
  let L : X→L[ℝ] X := (r⁻¹ • ContinuousLinearMap.fst ℝ E W).prod (ContinuousLinearMap.snd ℝ E W)
  obtain ⟨K,hK⟩:=ordered_joint_lipschitz (a:=a₀) hr hr1 hd hsmall hForce Y Q hY hQ u
  have hOc : ContDiff ℝ 1 (observe r t θ Q u) :=
    contDiff_iff_contDiffAt.mpr (fun p=>observe_smooth (n:=1) (hQC.contDiffAt (x:=p)) u)
  have hO : ContDiff ℝ 1 O := hOc.comp L.contDiff
  have hOL : LipschitzWith _ O := hK.comp L.lipschitzWith
  have hscale(y:E):r • (r⁻¹ • y)=y:=by rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hPush(y:E):Measure.map (fun z=>O (y,z)) Γ=(pairObservationJoint μ y r t θ).fst:=by
    simpa only [O,observe,u,μ,F,Γ,hscale] using (ordered_endpoint_law hk ha hr hr1 hU hsc hLip x₀ hmode hd (r⁻¹ • y)
      (fun z=>Y (r⁻¹ • y,z)) (fun z=>Q (r⁻¹ • y,z)) (fun z=>hY _) (fun z=>hQ _))
  have hb:=ordered_noise_inverse hk ha hr hr1 hU hsc hLip x₀ hmode hd (r⁻¹ • x)
    (fun z=>Y (r⁻¹ • x,z)) (fun z=>Q (r⁻¹ • x,z)) (fun z=>hY _) (fun z=>hQ _) u
  have he:=calibrated_law_adjoint hk ha hr hU hsc hLip x₀ hmode (t,θ) hd O hO hOL hPush x
    hb.1 (fun z=>(hb.2 z).2) ψ hψ hψs v
  have hG : (t,θ)=(orderedGain t θ false u,orderedGain t θ true u) := by
    norm_num [u,orderedGain,horizRamp,vertRamp]
  have hscore(z:W):pairForce μ F r x (t,θ) (O (x,z))=Q (r⁻¹ • x,z) u := by
    have h:=pairForce_obs r t θ (r⁻¹ • x) z.1 z.2 F (Y (r⁻¹ • x,z)) (Q (r⁻¹ • x,z))
      (hY _) (fun s=>by
        rw [hQ]
        exact (hEq ((width_bounds hr hr1 hd s).1.trans_le (width_bounds hr hr1 hd s).2.1) _).symm) u hG
    rw [hscale] at h
    exact h
  change (∫ z,ψ z*inner ℝ (pairForce μ F r x (t,θ) (O (x,z))-meanForce μ F r x) v ∂Γ)=_ at he
  simpa only [hscore,hEq hr x] using he

end Actual
end
end ColdStartV13.SignedAngularPhysicalAdjoint
#print axioms ColdStartV13.SignedAngularPhysicalAdjoint.ordered_joint_lipschitz

#print axioms ColdStartV13.SignedAngularPhysicalAdjoint.center_pair_of_exact_law
#print axioms ColdStartV13.SignedAngularPhysicalAdjoint.inverse_regular

#print axioms ColdStartV13.SignedAngularPhysicalAdjoint.calibrated_law_adjoint

#print axioms ColdStartV13.SignedAngularPhysicalAdjoint.ordered_endpoint_adjoint

