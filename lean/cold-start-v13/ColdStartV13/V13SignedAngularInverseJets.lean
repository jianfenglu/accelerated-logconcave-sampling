import ColdStartV13.V13SignedAngularAdjointColumn
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import ColdStartV13.V13SignedAngularOrderedLift
open Set Filter Finset
open scoped Topology
namespace ColdStartV13.SignedAngularInverseJets
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
section Algebra
local notation "A" => E→L[ℝ]E
/-- Solve each Taylor coefficient of the canonical inverse, at any
invertible signed prefix. The positive derivatives of the direct
Jacobian appear multiplied only by strictly lower inverse derivatives. -/
theorem inverse_jet (D:ℝ→A) (n:ℕ) (z:ℝ)
    (hd:ContDiffAt ℝ (n+1:ℕ) D z) (hi:(D z).IsInvertible):
    let J:=fun s=>(D s).inverse
    iteratedDeriv (n+1) J z = - J z * (∑i ∈ range (n+1),
      ((n+1).choose (i+1):A) * iteratedDeriv (i+1) D z * iteratedDeriv (n-i) J z):=by
  intro J
  have hj:ContDiffAt ℝ (n+1:ℕ) J z:=hi.contDiffAt_map_inverse.comp z hd
  have he : D*J =ᶠ[𝓝 z] fun _=>1:=by
    filter_upwards [hd.continuousAt.eventually hi.eventually_nhds] with s hs
    exact hs.self_comp_inverse
  have heqn:=he.iteratedDeriv_eq (n+1)
  rw [iteratedDeriv_mul hd hj,iteratedDeriv_const,sum_range_succ'] at heqn
  simp at heqn
  let R:=∑i ∈ range (n+1),((n+1).choose (i+1):A)*iteratedDeriv (i+1) D z*iteratedDeriv (n-i) J z
  change R+D z * iteratedDeriv (n+1) J z=0 at heqn
  have hless:D z * iteratedDeriv (n+1) J z= -R :=eq_neg_of_add_eq_zero_right heqn
  have he' := congrArg (fun u:A=>J z*u) hless
  have hJD:J z*D z=1:=hi.inverse_comp_self
  simpa only [←mul_assoc,hJD,one_mul,mul_neg,neg_mul,R] using he'
end Algebra
section Physical
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularAdjointRegularity ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowGainKernel ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularChart
variable {ι:Type} [Fintype ι]
local notation "S" => V ι
local notation "X" => S×(S×S)
local notation "Path" => C(UnitInterval,S)
local notation "R" => X→L[ℝ]X

def gainKernel (r t θ:ℝ) (u:UnitInterval):Path→L[ℝ]X:=
  let L:=fun j:Bool=>(ContinuousMap.evalCLM ℝ u : Path→L[ℝ]S).comp
    (prefixCLM (slope 1 1 j) (slope_integrable 1 1 j))
  (ContinuousLinearMap.inr ℝ S (S×S)).comp (r • ((t • L false).prod (θ • L true)))

theorem lift_eq (r t θ:ℝ) (Q:X→Path) (u:UnitInterval) (p:X):
    lifted r t θ Q u p = p - gainKernel r t θ u (Q p) := by
  obtain ⟨v,w,e⟩:=p
  change (v,w-r • _,e-r • _) = _
  simp only [gainKernel,prefix_factor t θ,Bool.false_eq_true,ite_false,ite_true,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,ContinuousLinearMap.prod_apply,
    smul_apply,Prod.smul_mk,Prod.mk_sub_mk,sub_zero]
  rfl

theorem lifted_jac (r t θ:ℝ) (Q:X→Path) (u:UnitInterval) (p:X) (hq:DifferentiableAt ℝ Q p):
    fderiv ℝ (lifted r t θ Q u) p = 1-(gainKernel r t θ u).comp (fderiv ℝ Q p):=by
  rw [funext (lift_eq r t θ Q u)]
  exact ((hasFDerivAt_id p).sub ((gainKernel r t θ u).hasFDerivAt.comp p hq.hasFDerivAt)).fderiv

/-- Spatial projection commutes with the whole path Jacobian. Only the
one fixed signed prefix/ramp and its scalar gain vary with angle. -/
theorem force_path_spatial_jet {G:Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (n:ℕ) (Q:ℝ×X→G) (p:X) (z:ℝ)
    (hq:ContDiffAt ℝ (n+1:ℕ) Q (z,p)):
    ContDiffAt ℝ n (fun s=>fderiv ℝ (fun y=>Q (s,y)) p) z:=by
  let i:=ContinuousLinearMap.inr ℝ ℝ X
  let g:=fun s:ℝ=>(s,p)
  have hg:ContDiff ℝ n g:=contDiff_id.prodMk contDiff_const
  have hc:=((hq.fderiv_right (m:=n) (by norm_num)).comp z hg.contDiffAt).clm_comp (f:=fun _=>i) contDiffAt_const
  apply hc.congr_of_eventuallyEq
  have he:∀ᶠ s in 𝓝 z,DifferentiableAt ℝ Q (s,p):= hg.continuous.continuousAt.eventually
    ((hq.eventually (by simp)).mono fun q h=>h.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n))
  exact he.mono fun s hs=>(hs.hasFDerivAt.comp p (hasFDerivAt_prodMk_right s p)).fderiv

theorem augmented_smooth (n:ℕ) (r t ψ:ℝ) (u:UnitInterval) (Q:ℝ×X→Path) (p:ℝ×X)
    (hq:ContDiffAt ℝ n Q p):
    ContDiffAt ℝ n (fun q:ℝ×X=>lifted r t (signedAngle ψ q.1) (fun y=>Q (q.1,y)) u q.2) p:=by
  let L:=fun j:Bool=>(ContinuousMap.evalCLM ℝ u : Path→L[ℝ]S).comp
    (prefixCLM (slope 1 1 j) (slope_integrable 1 1 j))
  have hLC(j:Bool):ContDiffAt ℝ n (fun q:ℝ×X=>L j (Q q)) p:=(L j).contDiff.contDiffAt.comp p hq
  have hf : ContDiff ℝ n (fun q:ℝ×X=>q.2.2.1) := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hs : ContDiff ℝ n (fun q:ℝ×X=>q.2.2.2) := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hg : ContDiff ℝ n (fun q:ℝ×X=>signedAngle ψ q.1) := contDiff_const.mul (contDiff_const.sub contDiff_fst)
  have he : (fun q:ℝ×X=>lifted r t (signedAngle ψ q.1) (fun y=>Q (q.1,y)) u q.2)=
      fun q=>(q.2.1,q.2.2.1-r • (t • (L false (Q q))),q.2.2.2-r • (signedAngle ψ q.1 • (L true (Q q)))) := by
    funext q
    simp only [lifted,observe,obs,prefix_factor t (signedAngle ψ q.1),Bool.false_eq_true,ite_false,ite_true,L]
    rfl
  rw [he]
  exact (contDiffAt_fst.comp p contDiffAt_snd).prodMk ((hf.contDiffAt.sub (((hLC false).const_smul t).const_smul r)).prodMk
    (hs.contDiffAt.sub ((hg.contDiffAt.smul (hLC true)).const_smul r)))

theorem original_inverse_recurrence (r t ψ:ℝ) (Q:ℝ×X→Path) (u:UnitInterval) (p:X) (n:ℕ) (z:ℝ)
    (hq:ContDiffAt ℝ (n+2:ℕ) Q (z,p))
    (hi:(fderiv ℝ (lifted r t (signedAngle ψ z) (fun q=>Q (z,q)) u) p).IsInvertible) :
    let D:=fun s=>fderiv ℝ (lifted r t (signedAngle ψ s) (fun q=>Q (s,q)) u) p
    let B:=fun s=>fderiv ℝ (fun y=>Q (s,y)) p
    let J:=fun s=>(D s).inverse
    let F:=fun s=>(1:R)-(gainKernel r t (signedAngle ψ s) u).comp (B s)
    iteratedDeriv (n+1) J z= -J z*(∑i ∈ range (n+1),
      ((n+1).choose (i+1):R)*iteratedDeriv (i+1) F z*iteratedDeriv (n-i) J z):=by
  intro D B J F
  let Ω:=fun q:ℝ×X=>lifted r t (signedAngle ψ q.1) (fun y=>Q (q.1,y)) u q.2
  have hΩ:ContDiffAt ℝ (n+2:ℕ) Ω (z,p):=augmented_smooth (n+2) r t ψ u Q (z,p) hq
  have hD:ContDiffAt ℝ (n+1:ℕ) D z:=force_path_spatial_jet (n+1) Ω p z hΩ
  have hDF:D =ᶠ[𝓝 z] F:=by
    let g:=fun s:ℝ=>(s,p)
    have hg:Continuous g:=continuous_id.prodMk continuous_const
    have he:∀ᶠ s in 𝓝 z,DifferentiableAt ℝ Q (s,p):= hg.continuousAt.eventually
      (((hq.of_le (m:=1) (by exact_mod_cast (show 1≤n+2 by omega))).eventually (by simp)).mono fun q h=>h.differentiableAt one_ne_zero)
    exact he.mono fun s hs=>lifted_jac r t (signedAngle ψ s) _ u p
      ((hs.hasFDerivAt.comp p (hasFDerivAt_prodMk_right s p)).differentiableAt)
  have h:=inverse_jet D n z hD hi
  simpa only [fun k=>hDF.iteratedDeriv_eq k] using h
end Physical
end
end ColdStartV13.SignedAngularInverseJets
#print axioms ColdStartV13.SignedAngularInverseJets.original_inverse_recurrence
#print axioms ColdStartV13.SignedAngularInverseJets.inverse_jet

