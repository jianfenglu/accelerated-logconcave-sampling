import ColdStartV13.V13SignedAngularSkewRule
import ColdStartV13.GaussianHilbertSchmidt
open Set Filter Finset InnerProductSpace
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularSkewRule
namespace ColdStartV13.SignedAngularMaterialSkewIdentity
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "W" => V ι
local notation "E" => V κ
local notation "R" => W→L[ℝ]W

def cross (H:E→L[ℝ]E) (h d:E→L[ℝ]W) : R :=
  (h.comp H).comp d.adjoint - (d.comp H).comp h.adjoint

def column (K:W→R) (i:ι) (w:W):W:=K w (basisDir i)

theorem entry_transpose (L:R) (i j:ι):L (basisDir j) i=L.adjoint (basisDir i) j:=by
  have h:=ContinuousLinearMap.adjoint_inner_left L (basisDir j) (basisDir i)
  rw [real_inner_comm (L (basisDir j)) (basisDir i)] at h
  simpa [basisDir,EuclideanSpace.inner_single_right] using h.symm

theorem noiseDiv_sub (f g:ι→W→ℝ) (w:W)
    (hf:∀i,DifferentiableAt ℝ (f i) w) (hg:∀i,DifferentiableAt ℝ (g i) w) :
    noiseDiv univ (fun i p=>f i p-g i p) w=noiseDiv univ f w-noiseDiv univ g w:=by
  unfold noiseDiv adjoint partialD
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h:=((hf i).hasFDerivAt.sub (hg i).hasFDerivAt).fderiv
  change fderiv ℝ (fun p=>f i p-g i p) w = _ at h
  rw [h,sub_apply,mul_sub]
  ring

/-- Fixed-prefix skew identity, with ordered signs. The two
material derivatives really are the paired Gaussian divergences;
we neither differentiate nor take norms of a raw Gaussian mark. -/
theorem crossed_material_as_div (J:W→R) (H:W→E→L[ℝ]E) (h d:E→L[ℝ] W)
    (hJ:Differentiable ℝ J) (hH:Differentiable ℝ H)
    (hSym:∀p,(H p).adjoint=H p)
    (M₁ M₂:W→E) (r:ℝ) (w:W)
    (h₁:∀v:E,inner ℝ (M₁ w) v=r*noiseDiv univ
      (fun i p=>J p (d (H p v)) i) w)
    (h₂:∀v:E,inner ℝ (M₂ w) v=r*noiseDiv univ
      (fun i p=>J p (h (H p v)) i) w) :
    h (M₁ w)-d (M₂ w)=
      r • vectorDiv univ (column (fun p=>(cross (H p) h d).comp (J p).adjoint)) w:=by
  let K:=fun p=>(cross (H p) h d).comp (J p).adjoint
  let Ad:R→L[ℝ]R := (ContinuousLinearMap.adjoint (𝕜:=ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hA:Differentiable ℝ (fun p=>(J p).adjoint):=Ad.differentiable.comp hJ
  have hK:Differentiable ℝ K:=
    ((((differentiable_const h).clm_comp hH).clm_comp (differentiable_const d.adjoint)).sub
      (((differentiable_const d).clm_comp hH).clm_comp (differentiable_const h.adjoint))).clm_comp
      hA
  have hD(i:ι):DifferentiableAt ℝ (column K i) w:=
    (hK w).clm_apply (differentiableAt_const _)
  have he(i j:ι)(p:W): column K j p i =
      J p (d (H p (h.adjoint (basisDir i)))) j - J p (h (H p (d.adjoint (basisDir i)))) j:=by
    change K p (basisDir j) i=_
    rw [entry_transpose]
    simp [K,cross,hSym,ContinuousLinearMap.adjoint_comp,map_sub]
  apply PiLp.ext
  intro i
  rw [PiLp.sub_apply,PiLp.smul_apply]
  change (h (M₁ w)) i-(d (M₂ w)) i=r*_
  have hhi(v:E):(h v) i=inner ℝ v (h.adjoint (basisDir i)):=by
    have h':=ContinuousLinearMap.adjoint_inner_left h v (basisDir i)
    rw [real_inner_comm v (h.adjoint (basisDir i)),real_inner_comm (h v) (basisDir i)] at h'
    simpa [basisDir,EuclideanSpace.inner_single_right] using h'.symm
  have hdi(v:E):(d v) i=inner ℝ v (d.adjoint (basisDir i)):=by
    have h':=ContinuousLinearMap.adjoint_inner_left d v (basisDir i)
    rw [real_inner_comm v (d.adjoint (basisDir i)),real_inner_comm (d v) (basisDir i)] at h'
    simpa [basisDir,EuclideanSpace.inner_single_right] using h'.symm
  rw [hhi,hdi,h₁,h₂,←mul_sub,vectorDiv_coord univ _ w (fun j _=>hD j),show
    (fun j p=>column K j p i)=(fun j p=>J p (d (H p (h.adjoint (basisDir i)))) j-
      J p (h (H p (d.adjoint (basisDir i)))) j) from funext fun j=>funext fun p=>he i j p]
  rw [noiseDiv_sub]
  · intro j
    exact (EuclideanSpace.proj j:W→L[ℝ]ℝ).differentiableAt.comp w
      ((hJ w).clm_apply (d.differentiableAt.comp w ((hH w).clm_apply (differentiableAt_const _))))
  · intro j
    exact (EuclideanSpace.proj j:W→L[ℝ]ℝ).differentiableAt.comp w
      ((hJ w).clm_apply (h.differentiableAt.comp w ((hH w).clm_apply (differentiableAt_const _))))
end
end ColdStartV13.SignedAngularMaterialSkewIdentity
#print axioms ColdStartV13.SignedAngularMaterialSkewIdentity.crossed_material_as_div

