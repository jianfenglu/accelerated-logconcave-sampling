import ColdStartV13.V13SignedAngularMixedPartial
import ColdStartV13.V13SignedAngularDivergenceProduct
open Set Filter Finset
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularSkewRule
namespace ColdStartV13.SignedAngularActualCommutator
noncomputable section
section Mixed
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- True physical mixed derivative swap, without assuming a
separate mixed regularity witness or differentiating a raw mark. -/
theorem swap_seed (f:ℝ×X→Y) (z:ℝ) (x:X) (v:X) (h:ContDiffAt ℝ 2 f (z,x)) :
    fderiv ℝ (fun q=>deriv (fun t=>f (t,q)) z) x v =
      deriv (fun t=>fderiv ℝ (fun q=>f (t,q)) x v) z:=by
  let e:ℝ×X:=((1:ℝ),(0:X))
  let A:(ℝ×X→L[ℝ]Y)→L[ℝ]Y:=ContinuousLinearMap.apply ℝ Y e
  let B:(ℝ×X→L[ℝ]Y)→L[ℝ]Y:=ContinuousLinearMap.apply ℝ Y (0,v)
  let F:=fderiv ℝ f
  have hF:ContDiffAt ℝ 1 F (z,x):=h.fderiv_right (m:=1) (by norm_num)
  have hdf:∀ᶠ p in 𝓝 (z,x),DifferentiableAt ℝ f p:=
    (h.eventually (by norm_num)).mono (fun p hp=>hp.differentiableAt (by norm_num))
  have hL:(fun q=>deriv (fun t=>f (t,q)) z)=ᶠ[𝓝 x](fun q=>A (F (z,q))):=by
    apply ((continuousAt_const.prodMk continuousAt_id).eventually hdf).mono
    intro q hq
    have hh:HasDerivAt (fun t:ℝ=>(t,q)) e z:=(hasDerivAt_id z).prodMk (hasDerivAt_const z q)
    exact (hq.hasFDerivAt.comp_hasDerivAt z hh).deriv
  have hR:(fun t=>fderiv ℝ (fun q=>f (t,q)) x v)=ᶠ[𝓝 z](fun t=>B (F (t,x))):=by
    apply ((continuousAt_id.prodMk continuousAt_const).eventually hdf).mono
    intro t ht
    have hh:=ht.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    exact congrArg (fun D:X→L[ℝ]Y=>D v) hh.fderiv
  rw [hL.fderiv_eq,hR.deriv_eq]
  have hdL:HasFDerivAt (fun q=>A (F (z,q))) (A.comp ((fderiv ℝ F (z,x)).comp (ContinuousLinearMap.inr ℝ ℝ X))) x:=
    A.hasFDerivAt.comp x ((hF.differentiableAt one_ne_zero).hasFDerivAt.comp x (hasFDerivAt_prodMk_right z x))
  have hdR:HasDerivAt (fun t=>B (F (t,x))) (B (fderiv ℝ F (z,x) e)) z:=
    B.hasFDerivAt.comp_hasDerivAt z ((hF.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_id z).prodMk (hasDerivAt_const z x)))
  rw [hdL.fderiv,hdR.deriv]
  exact (h.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq (0,v) e
end Mixed

section Divergence
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
local notation "W"=>V ι

/-- The first angular derivative passes through the entire scalar
Gaussian adjoint in active slots, under genuine local mixed C² regularity. -/
theorem angular_divergence (U:ι→ℝ×W→ℝ) (z:ℝ) (p:W)
    (h:∀i,ContDiffAt ℝ 2 (U i) (z,p)) :
    deriv (fun t=>noiseDiv univ (fun i w=>U i (t,w)) p) z =
      noiseDiv univ (fun i w=>deriv (fun t=>U i (t,w)) z) p:=by
  have hS(i:ι):DifferentiableAt ℝ (fun t=>U i (t,p)) z:=
    ((h i).comp z (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hD(i:ι):DifferentiableAt ℝ (fun t=>partialD i (fun w=>U i (t,w)) p) z:=by
    let L:(ℝ×W→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ (0,basisDir i)
    have hs:=((h i).fderiv_right (m:=1) (by norm_num)).comp z
      ((contDiffAt_id (n:=1)).prodMk contDiffAt_const)
    have hE:(fun t=>partialD i (fun w=>U i (t,w)) p)=ᶠ[𝓝 z]fun t=>L (fderiv ℝ (U i) (t,p)):=by
      have hb:ContinuousAt (fun t:ℝ=>(t,p)) z:=continuousAt_id.prodMk continuousAt_const
      apply (hb.eventually ((h i).eventually (by norm_num))).mono
      intro t ht
      have hh:=((ht.differentiableAt (by norm_num)).hasFDerivAt.comp p (hasFDerivAt_prodMk_right t p)).fderiv
      exact congrArg (fun F:W→L[ℝ]ℝ=>F (basisDir i)) hh
    exact (L.differentiableAt.comp z (hs.differentiableAt one_ne_zero)).congr_of_eventuallyEq hE
  unfold noiseDiv adjoint
  rw [deriv_fun_sum]
  · apply sum_congr rfl
    intro i _
    rw [deriv_fun_sub ((hS i).const_mul (p i)) (hD i),deriv_const_mul _ (hS i)]
    exact congrArg (fun y:ℝ=>p i*deriv (fun t=>U i (t,p)) z-y) (swap_seed (U i) z p (basisDir i) (h i)).symm
  · intro i _
    exact ((hS i).const_mul (p i)).sub (hD i)
end Divergence
end
end ColdStartV13.SignedAngularActualCommutator
#print axioms ColdStartV13.SignedAngularActualCommutator.swap_seed
#print axioms ColdStartV13.SignedAngularActualCommutator.angular_divergence

