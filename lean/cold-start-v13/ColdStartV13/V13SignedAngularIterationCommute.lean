import ColdStartV13.V13SignedAngularActualCommutator
open Set Filter Finset
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularSkewRule
open ColdStartV13.SignedAngularMixedPartial ColdStartV13.SignedAngularActualCommutator
namespace ColdStartV13.SignedAngularIterationCommute
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
local notation "W"=>V ι

theorem noiseDiv_congr_eventually (U V:ι→W→ℝ) (p:W) (h:∀i,U i=ᶠ[𝓝 p] V i):
    noiseDiv univ U p=noiseDiv univ V p:=by
  unfold noiseDiv adjoint partialD
  apply sum_congr rfl
  intro i _
  rw [(h i).eq_of_nhds,(h i).fderiv_eq]

/-- All angular derivatives commute with the genuine Gaussian
divergence as a local identity on the admissible gain strip. -/
theorem iterated_angular_divergence (U:ι→ℝ×W→ℝ) (S:Set (ℝ×W)) (hS:IsOpen S)
    (k:ℕ) (z:ℝ) (p:W) (hp:(z,p)∈S)
    (h:∀(i:ι) (q:ℝ×W),q∈S→ContDiffAt ℝ (k+1:ℕ) (U i) q):
    iteratedDeriv k (fun t=>noiseDiv univ (fun i w=>U i (t,w)) p) z =
      noiseDiv univ (fun i w=>zj k (U i) (z,w)) p:=by
  induction k generalizing z with
  | zero =>rfl
  | succ k ih =>
    have hsmall(i:ι)(q:ℝ×W)(hq:q∈S):ContDiffAt ℝ (k+1:ℕ) (U i) q:=
      (h i q hq).of_le (by exact_mod_cast Nat.le_succ (k+1))
    have hEq:(iteratedDeriv k (fun t=>noiseDiv univ (fun i w=>U i (t,w)) p))=ᶠ[𝓝 z]
        (fun t=>noiseDiv univ (fun i w=>zj k (U i) (t,w)) p):=by
      have hc:ContinuousAt (fun t:ℝ=>(t,p)) z:=continuousAt_id.prodMk continuousAt_const
      apply (hc.eventually (hS.mem_nhds hp)).mono
      intro t ht
      exact ih t ht hsmall
    rw [iteratedDeriv_succ,hEq.deriv_eq]
    have hu(i:ι):ContDiffAt ℝ 2 (zj k (U i)) (z,p):=joint_zj_smooth k 2 (h i (z,p) hp)
    rw [angular_divergence (fun i=>zj k (U i)) z p hu]
    apply noiseDiv_congr_eventually
    intro i
    have hc:ContinuousAt (fun w:W=>(z,w)) p:=continuousAt_const.prodMk continuousAt_id
    apply (hc.eventually (hS.mem_nhds hp)).mono
    intro w hw
    have hg:ContDiffAt ℝ 1 (zj k (U i)) (z,w):=joint_zj_smooth k 1 (hsmall i (z,w) hw)
    have ht:HasDerivAt (fun t:ℝ=>(t,w)) ((1:ℝ),(0:W)) z:=
      (hasDerivAt_id z).prodMk (hasDerivAt_const z w)
    exact ((hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z ht).deriv
end
end ColdStartV13.SignedAngularIterationCommute
#print axioms ColdStartV13.SignedAngularIterationCommute.iterated_angular_divergence

