import ColdStartV13.V13SignedAngularCenterColumn
import ColdStartV13.V13SignedAngularFiniteAdjoint

/-! Smooth original angular adjoint tensor before differentiating
the center-score equality on the signed disk. -/
open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.SignedAngularOrderedLift
open ColdStartV13.GaussianSobolev ColdStartV13.V13OrderedGainGeometry
namespace ColdStartV13.SignedAngularAdjointRegularity
noncomputable section
section Generic
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [FiniteDimensional ℝ W]

def adjField (O:ℝ×(X×W)→W) (x v:X) (q:ℝ×W) : W :=
  -((fderiv ℝ (fun w=>O (q.1,(x,w))) q.2).inverse (fderiv ℝ (fun y=>O (q.1,(y,q.2))) x v))

theorem adjField_smooth (N:ℕ) (O:ℝ×(X×W)→W) (x v:X) (p:ℝ×W)
    (hO:ContDiffAt ℝ (N+1:ℕ) O (p.1,(x,p.2)))
    (hbij:Function.Bijective (fderiv ℝ (fun w=>O (p.1,(x,w))) p.2)) :
    ContDiffAt ℝ N (adjField O x v) p := by
  let σ:=fun q:ℝ×W=>(q.1,(x,q.2))
  have hc : ContDiff ℝ N σ:=contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  let Z:W→L[ℝ]ℝ×(X×W) := (ContinuousLinearMap.inr ℝ ℝ (X×W)).comp (ContinuousLinearMap.inr ℝ X W)
  let C:X→L[ℝ]ℝ×(X×W) := (ContinuousLinearMap.inr ℝ ℝ (X×W)).comp (ContinuousLinearMap.inl ℝ X W)
  let D:=fun q:ℝ×W=>fderiv ℝ O (σ q)
  let A:=fun q:ℝ×W=>(D q).comp Z
  let B:=fun q:ℝ×W=>(D q).comp C
  have hD:ContDiffAt ℝ N D p:=(hO.fderiv_right (by norm_num)).comp p hc.contDiffAt
  have hA:ContDiffAt ℝ N A p:=hD.clm_comp contDiffAt_const
  have hB:ContDiffAt ℝ N B p:=hD.clm_comp contDiffAt_const
  have hAZ (q:ℝ×W) (hq:DifferentiableAt ℝ O (σ q)):
      fderiv ℝ (fun w=>O (q.1,(x,w))) q.2=A q := by
    have hj:= (hasFDerivAt_prodMk_right (𝕜:=ℝ) q.1 (x,q.2)).comp q.2 (hasFDerivAt_prodMk_right x q.2)
    exact (hq.hasFDerivAt.comp q.2 hj).fderiv
  have hBX (q:ℝ×W) (hq:DifferentiableAt ℝ O (σ q)):
      fderiv ℝ (fun y=>O (q.1,(y,q.2))) x=B q := by
    have hj : HasFDerivAt (fun y:X=>(q.1,(y,q.2))) C x :=
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) q.1 (x,q.2)).comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x q.2)
    exact (hq.hasFDerivAt.comp x hj).fderiv
  rw [hAZ p (hO.differentiableAt (by exact_mod_cast Nat.succ_ne_zero N))] at hbij
  have hInv:(A p).IsInvertible:=⟨(LinearEquiv.ofBijective (A p).toLinearMap hbij).toContinuousLinearEquiv,rfl⟩
  have hcont:ContDiffAt ℝ N (fun q=>-((A q).inverse (B q v))) p:=
    ((hInv.contDiffAt_map_inverse.comp p hA).clm_apply (hB.clm_apply contDiffAt_const)).neg
  apply hcont.congr_of_eventuallyEq
  have hd:∀ᶠ q in 𝓝 p,DifferentiableAt ℝ O (σ q):=hc.continuous.continuousAt.eventually
    ((hO.eventually (by simp)).mono fun q h=>h.differentiableAt (by exact_mod_cast Nat.succ_ne_zero N))
  exact hd.mono fun q h=>by simp only [adjField,hAZ q h,hBX q h]
end Generic

section Actual
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "W" => E × E
local notation "X" => E × (E × E)
local notation "Path" => C(UnitInterval,E)

/-- The active prefix functional is a fixed linear spatial map times
the raw signed gain, on both legs and at the corner. -/
theorem prefix_factor (t θ:ℝ) (j:Bool) (Q:Path) (u:UnitInterval) :
    prefixCLM (slope t θ j) (slope_integrable t θ j) Q u=
    (if j then θ else t) • prefixCLM (slope 1 1 j) (slope_integrable 1 1 j) Q u := by
  simp only [prefixCLM_apply,←integral_smul]
  apply integral_congr_ae
  filter_upwards with s
  rw [smul_smul]
  congr 1
  by_cases hs:s∈leg j <;> cases j <;> simp [ColdStartV13.V13OrderedGainGeometry.slope,hs] <;> ring

def observationFamily (r t ψ:ℝ) (Q:ℝ×X→Path) (u:UnitInterval) (p:ℝ×X) : W :=
  observe r t (signedAngle ψ p.1) (fun q=>Q (p.1,q)) u (r⁻¹ • p.2.1,p.2.2)

/-- Joint signed-angle and seed C^n regularity of the literal
two observed rows in physical center coordinates. -/
theorem observationFamily_smooth (N:ℕ) (r t ψ:ℝ) (Q:ℝ×X→Path) (u:UnitInterval) (p:ℝ×X)
    (hQ:ContDiffAt ℝ N Q (p.1,(r⁻¹ • p.2.1,p.2.2))) :
    ContDiffAt ℝ N (observationFamily r t ψ Q u) p := by
  let σ:=fun q:ℝ×X=>(q.1,(r⁻¹ • q.2.1,q.2.2))
  have hc : ContDiff ℝ N σ:=contDiff_fst.prodMk
    (((contDiff_fst.comp contDiff_snd).const_smul (r⁻¹)).prodMk (contDiff_snd.comp contDiff_snd))
  let L:=fun j:Bool=>(ContinuousMap.evalCLM ℝ u : Path→L[ℝ]E).comp
    (prefixCLM (slope 1 1 j) (slope_integrable 1 1 j))
  have hLC(j:Bool):ContDiffAt ℝ N (fun q:ℝ×X=>L j (Q (σ q))) p:=
    (L j).contDiff.contDiffAt.comp p (hQ.comp p hc.contDiffAt)
  have hf : ContDiff ℝ N (fun q:ℝ×X=>q.2.2.1) := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hs : ContDiff ℝ N (fun q:ℝ×X=>q.2.2.2) := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hg : ContDiff ℝ N (fun q:ℝ×X=>signedAngle ψ q.1) := by unfold signedAngle;fun_prop
  have he : observationFamily r t ψ Q u = fun q:ℝ×X=>
      (q.2.2.1-r • (t • (L false (Q (σ q)))),q.2.2.2-r • (signedAngle ψ q.1 • (L true (Q (σ q))))) := by
    funext q
    simp only [observationFamily,observe,obs,prefix_factor t (signedAngle ψ q.1),Bool.false_eq_true,ite_false,ite_true,L,σ]; rfl
  rw [he]
  exact (hf.contDiffAt.sub (((hLC false).const_smul t).const_smul r)).prodMk
    (hs.contDiffAt.sub ((hg.contDiffAt.smul (hLC true)).const_smul r))
end Actual
end
end ColdStartV13.SignedAngularAdjointRegularity
#print axioms ColdStartV13.SignedAngularAdjointRegularity.adjField_smooth
#print axioms ColdStartV13.SignedAngularAdjointRegularity.observationFamily_smooth

