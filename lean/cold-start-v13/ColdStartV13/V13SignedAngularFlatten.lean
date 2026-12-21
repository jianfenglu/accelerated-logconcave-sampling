import ColdStartV13.V13SignedAngularPairBochner
import ColdStartV13.V13SignedAngularSkewRule
open Set Filter Finset MeasureTheory
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularPairBochner
open ColdStartV13.SignedAngularProductDiv ColdStartV13.SignedAngularSkewRule
namespace ColdStartV13.SignedAngularFlatten
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "D" => V (ι⊕ι)

/-- Flatten the two existing Gaussian variables without altering
any derivative, output chart, or divergence. -/
theorem flat_scaled_divergence (K:D→D) (hK:ContDiff ℝ 1 K) (z:D) (r:ℝ) :
    div (fun p:W=>r • split ι (K ((split ι).symm p))) (split ι z)=
      r*noiseDiv univ (fun i (p:D)=>K p i) z:=by
  let U:=fun p:W=>r • split ι (K ((split ι).symm p))
  have hU:ContDiff ℝ 1 U:=(((split ι).toContinuousLinearMap.contDiff).comp
    (hK.comp (split ι).symm.toContinuousLinearMap.contDiff)).const_smul r
  have h:=flat_div U hU z
  have he(i:ι⊕ι)(x:D):coord (tag i) (split ι x)=x i:=by cases i <;> rfl
  have hK₁(i:ι⊕ι):DifferentiableAt ℝ (fun p:D=>K p i) z:=
    (EuclideanSpace.proj i:D→L[ℝ]ℝ).differentiableAt.comp z (hK.differentiable one_ne_zero z)
  have hR(i:ι⊕ι):((coord (tag i) ∘ U) ∘ split ι)=(fun p:D=>r*K p i):=by
    funext p
    change coord (tag i) (r • split ι (K ((split ι).symm (split ι p))))=_
    rw [(split ι).symm_apply_apply]
    change coord (tag i) (split ι (r • K p))=_
    rw [he,PiLp.smul_apply,smul_eq_mul]
  rw [←h]
  simp_rw [hR]
  change noiseDiv univ (fun i p=>r*K p i) z=_
  unfold noiseDiv adjoint partialD
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have hd : fderiv ℝ (fun p=>r*K p i) z = r • fderiv ℝ (fun p=>K p i) z :=
    ((hK₁ i).hasFDerivAt.const_mul r).fderiv
  rw [hd,_root_.smul_apply,smul_eq_mul]
  ring
end
end ColdStartV13.SignedAngularFlatten
#print axioms ColdStartV13.SignedAngularFlatten.flat_scaled_divergence

