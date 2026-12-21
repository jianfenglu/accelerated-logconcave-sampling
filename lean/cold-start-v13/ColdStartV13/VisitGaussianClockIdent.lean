import ColdStartV13.VisitGaussianClockNative
import ColdStartV13.VisitFreshSkewOrbit
import ColdStartV13.V13SignedAngularSkewRule
import ColdStartV13.VisitGaussianForceMatrix
import ColdStartV13.V13SignedAngularOriginalReadoutPrice
import ColdStartV13.V13SignedAngularActualReadoutPrice
import ColdStartV13.V13SignedAngularRadiusCancellation
import ColdStartV13.V13SignedAngularInversePrice
import ColdStartV13.V13GainPhysicalSolution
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
open ColdStartV13.VisitGaussianClockData ColdStartV13.SignedAngularSkewRule
open ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul from ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianClockLie
open ColdStartV13.VisitGaussianClockPacked ColdStartV13.VisitGaussianClockPairLaw ColdStartV13.VisitGaussianClockStein
open ColdStartV13.SignedAngularProductDiv
open ColdStartV13.ClockActualJointSkew ColdStartV13.ClockFittedAllSlots
open private ColdStartV13.ClockActualJointSkew.partial_entry ColdStartV13.ClockActualJointSkew.matrix_entry_adjoint from ColdStartV13.ClockActualJointSkew
namespace ColdStartV13.VisitGaussianClockIdent
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)







omit [DecidableEq ι] in
private theorem src (x:E) (z:W):projectBlock (some false) (includeBlock none x+twoBlocks z)=projectBlock false z:=by
  apply PiLp.ext;intro i;simp [projectBlock,includeBlock,twoBlocks]

theorem literal (S:(E×E)→ℝ→E) (x:E) (s δ:ℝ) (φ:E≃E):
    let ρ:=Real.sqrt (1-s^2)/2
    let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (centerJac (fun p=>S p s) x w))
    let K:=restricted (entries (clockMatrix S x s δ φ)) x twoCoordinates twoCoordinates
    ∀i j z,K i j z=(δ/ρ^2)*skew M i j z:=by
  intro ρ M K i j z
  rcases i with ⟨b,i⟩;rcases j with ⟨d,j⟩
  let y:=includeBlock none x+twoBlocks z
  let P:=M (projectBlock (some false) y)
  change (((δ/ρ^2) • ((blockCLM (some false) (some true) P)-(blockCLM (some true) (some false) (realAdj P)))) (basisDir (some d,j))) (some b,i)=_
  simp only [_root_.smul_apply,PiLp.smul_apply,smul_eq_mul,_root_.sub_apply,PiLp.sub_apply]
  change (δ/ρ^2)*(entry (blockCLM (some false) (some true) P) (some b,i) (some d,j)-entry (blockCLM (some true) (some false) (realAdj P)) (some b,i) (some d,j))=_
  rw [ColdStartV13.ClockActualJointSkew.partial_entry,ColdStartV13.ClockActualJointSkew.partial_entry,ColdStartV13.ClockActualJointSkew.matrix_entry_adjoint]
  cases b <;> cases d <;> simp [skew,P,y,src]

private theorem div_scale (c:ℝ) (G:Bool×ι→W→ℝ) (hG:∀i,Differentiable ℝ (G i)) (z:W):
    divergence (fun i y=>c*G i y) z=c*divergence G z:=by
  unfold divergence adjoint;rw [mul_sum];apply sum_congr rfl;intro i _
  rw [ColdStartV13.GaussianSobolevGrowth.partial_const_mul i z (hG i z) c];ring

private theorem dM (M:E→E→L[ℝ]E) (b:E→E) (v:(E×E)→E×E) (hv:ContDiff ℝ 1 v)
    (he:∀ z,v z=(M z.1 z.2,b z.1)) (i j:ι):Differentiable ℝ (fun y=>entry (M y) i j):=by
  let f:=coord (false,i) ∘ v ∘ (fun y:E=>(y,basisDir j))
  have hf:ContDiff ℝ 1 f:=(coord_contDiff _).comp (hv.comp (contDiff_id.prodMk contDiff_const))
  have e:f=fun y=>entry (M y) i j:=by funext y;simp [f,he,coord,entry]
  rw [←e];exact hf.differentiable_one

/-- Lift the selected first-order physical pair field to the true Gaussian
divergence velocity in packed coordinates. δ has already been put in M and b;
the ρ² normalization cancels exactly. -/
theorem velocity {ρ:ℝ} (hρ:0<ρ) (M:E→E→L[ℝ]E) (b:E→E) (v:(E×E)→E×E)
    (hv:ContDiff ℝ 1 v) (he:∀ z,v z=(M z.1 z.2,b z.1))
    (stat:∀ f:(E×E)→ℝ,ContDiff ℝ 1 f→HasCompactSupport f→∫ z,fderiv ℝ f z (v z) ∂γ₂ ι=0)
    (K:ColdStartV13.VisitGaussianClockPowers.Matrix (Bool×ι))
    (hK:∀ i j z,K i j z=(ρ^2)⁻¹*skew M i j z) (z:W):
    vel ρ K z=join (v (cut z)):=by
  have hm:=dM M b v hv he
  have hs(i j:Bool×ι):Differentiable ℝ (skew M i j):=by
    rcases i with ⟨i,k⟩;rcases j with ⟨j,l⟩;cases i <;> cases j <;>
      first | exact differentiable_const _ | exact (hm _ _).comp (projectBlock false).differentiable | exact ((hm _ _).comp (projectBlock false).differentiable).neg
  apply PiLp.ext;intro i;rcases i with ⟨t,k⟩
  rw [vel_coord,funext (fun j=>funext (fun y=>hK (t,k) j y)),div_scale _ _ (hs (t,k)),←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hρ.ne'),one_mul,he]
  have h:=skew_div M hm z k
  cases t
  · rw [h.1];simp [VisitGaussianClockPairLaw.join,VisitGaussianClockPairLaw.cut,includeBlock]
  · rw [h.2,column M b v hv he stat];simp [VisitGaussianClockPairLaw.join,VisitGaussianClockPairLaw.cut,includeBlock]

private theorem scale_skew (δ:ℝ) (M:E→E→L[ℝ]E) (i j:Bool×ι) (w:W):
    skew (fun z=>δ • M z) i j w=δ*skew M i j w:=by
  rcases i with ⟨i,k⟩;rcases j with ⟨j,l⟩
  cases i <;> cases j <;> simp [skew,entry,PiLp.smul_apply]

theorem selected_velocity (S:(E×E)→ℝ→E) (x:E) (s δ:ℝ) (φ:E≃E) (b:E→E)
    (hρ:0<Real.sqrt (1-s^2)/2):
    let ρ:=Real.sqrt (1-s^2)/2
    let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (centerJac (fun p=>S p s) x w))
    let v:=fun p:E×E=>δ • (M p.1 p.2,b p.1)
    let K:=restricted (entries (clockMatrix S x s δ φ)) x twoCoordinates twoCoordinates
    ContDiff ℝ 1 v→(∀ f:(E×E)→ℝ,ContDiff ℝ 1 f→HasCompactSupport f→∫ z,fderiv ℝ f z (v z) ∂γ₂ ι=0)→
    (∀ i j z,K i j z= -K j i z) ∧ ∀z,vel ρ K z=join (v (cut z)):=by
  intro ρ M v K hv hstat
  have H:∀i j z,K i j z=(δ/ρ^2)*skew M i j z:=literal S x s δ φ
  have hs:∀i j z,K i j z=(ρ^2)⁻¹*skew (fun w=>δ • M w) i j z:=by
    intro i j z
    rw [H,scale_skew];dsimp only [ρ];ring
  refine ⟨fun i j z=>?_,velocity hρ (fun w=>δ • M w) (fun w=>δ • b w) v hv (fun _=>rfl) hstat K hs⟩
  rw [H,H];exact antiskew M _ _ _ _

theorem conjugate (ρ:ℝ) (K:ColdStartV13.VisitGaussianClockPowers.Matrix (Bool×ι)) (v:(E×E)→E×E)
    (hv:∀ z,vel ρ K z=join (v (cut z))) (Ψ:ℝ→E×E→E×E)
    (hp:∀u∈Icc (0:ℝ) 1,MeasurePreserving (Ψ u) (γ₂ ι) (γ₂ ι))
    (hΨ:∀u∈Icc (0:ℝ) 1,∀ z,HasDerivAt (fun t=>Ψ t z) (v (Ψ u z)) u):
    let P:=fun u z=>join (Ψ u (cut z))
    (∀u∈Icc (0:ℝ) 1,∀z,HasDerivWithinAt (fun t=>P t z) (vel ρ K (P u z)) (Icc 0 1) u) ∧
    ∀u∈Icc (0:ℝ) 1,MeasurePreserving (P u) (gaussian (Bool×ι)) (gaussian (Bool×ι)):=by
  intro P
  refine ⟨fun u hu z=>?_,fun u hu=>join_pres.comp ((hp u hu).comp cut_pres)⟩
  have H:HasDerivAt (fun t=>P t z) (join (v (Ψ u (cut z)))) u:=
    join.hasFDerivAt.comp_hasDerivAt u (hΨ u hu (cut z))
  rw [hv];change HasDerivWithinAt _ (join (v (cut (join (Ψ u (cut z)))))) _ _
  rw [cut_join];exact H.hasDerivWithinAt
end
end ColdStartV13.VisitGaussianClockIdent
#print axioms ColdStartV13.VisitGaussianClockIdent.velocity
