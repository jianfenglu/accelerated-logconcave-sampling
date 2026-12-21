import ColdStartV13.VisitCoefficientInitialPiola
import ColdStartV13.V13SignedAngularSkewRule
namespace ColdStartV13.VisitCoefficientSkewCoordinates
open Finset Set
open ColdStartV13.GaussianSobolev (V basisDir partialD divergence adjoint)
open ColdStartV13.VisitCoefficientZeroAdjoint ColdStartV13.VisitArrayConditioning
open ColdStartV13.SignedAngularSkewRule
open scoped ContDiff
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "W" => V I
local notation "Z" => V J

theorem div_trace (N : Z→Z) (hn : Differentiable ℝ N) (z : Z) :
    inner ℝ z (N z)-LinearMap.trace ℝ Z (fderiv ℝ N z).toLinearMap = divergence (fun i v=>N v i) z := by
  let B := EuclideanSpace.basisFun J ℝ
  have hb (i : J) : B i=basisDir i := EuclideanSpace.basisFun_apply _ _ _
  have hd (i : J) : partialD i (fun v=>N v i) z=(fderiv ℝ N z (B i)) i := by
    let L : Z→L[ℝ]ℝ := EuclideanSpace.proj i
    have hh := L.hasFDerivAt.comp z (hn z).hasFDerivAt
    change fderiv ℝ (L ∘ N) z (basisDir i)=_
    rw [hh.fderiv,←hb]
    rfl
  have hi : inner ℝ z (N z)=∑ i,z i*(N z i) := by
    simp only [PiLp.inner_apply]
    apply sum_congr rfl
    intro i _
    change (N z i)*z i=_
    ring
  unfold divergence adjoint
  rw [hi,sum_sub_distrib,LinearMap.trace_eq_matrix_trace ℝ B.toBasis]
  congr 1
  change (∑ i,_) = _
  apply sum_congr rfl
  intro i _
  rw [hd]
  change (LinearMap.toMatrix B.toBasis B.toBasis _) i i = _
  rw [LinearMap.toMatrix_apply]
  rfl

theorem adj_coord (J₀ : Z→L[ℝ]W) (F : W→W→L[ℝ]W) (y : W) (k : I) (i : J) :
    J₀.adjoint (phi F k y) i=F y (J₀ (basisDir i)) k := by
  have hi (v : Z) : inner ℝ (basisDir i) v=v i := by simp [basisDir,EuclideanSpace.inner_single_left]
  have hk (v : W) : inner ℝ v (basisDir k)=v k := by simp [basisDir,EuclideanSpace.inner_single_right]
  rw [←hi, J₀.adjoint_inner_right]
  change inner ℝ (J₀ (basisDir i)) ((F y).adjoint (basisDir k))=_
  rw [(F y).adjoint_inner_right,hk]

set_option maxHeartbeats 320000 in
theorem coordinates {m d : ℕ} (P : ArraySpace m d→L[ℝ]W) (J₀ : Z→L[ℝ]W)
    (hP : P.comp P.adjoint=J₀.comp J₀.adjoint) (b : W) (F : W→W→L[ℝ]W) (hF : ContDiff ℝ 2 F)
    (k : I) (z : Z) :
    gauss F P k (b+J₀ z) (J₀ z)=divergence (fun i y=>F (b+J₀ y) (J₀ (basisDir i)) k) z := by
  let A : Z→W := fun y=>b+J₀ y
  let f : W→W := phi F k
  let N : Z→Z := fun y=>J₀.adjoint (f (A y))
  have hA (y:Z) : HasFDerivAt A J₀ y:=J₀.hasFDerivAt.const_add b
  have hf : Differentiable ℝ f:=(phi_smooth F hF k).differentiable (by decide)
  have hN (y:Z) : HasFDerivAt N (J₀.adjoint.comp ((fderiv ℝ f (A y)).comp J₀)) y:=
    J₀.adjoint.hasFDerivAt.comp y ((hf (A y)).hasFDerivAt.comp y (hA y))
  have hd : Differentiable ℝ N:=fun y=>(hN y).differentiableAt
  have he : (fun i y=>N y i)=(fun i y=>F (A y) (J₀ (basisDir i)) k):=
    funext (fun i=>funext (fun y=>adj_coord J₀ F (A y) k i))
  apply Eq.trans _ ((div_trace N hd z).trans (congrArg (fun f=>divergence f z) he))
  unfold gauss
  change inner ℝ (J₀ z) (f (A z))-LinearMap.trace ℝ W (((fderiv ℝ f (A z)).comp (P.comp P.adjoint)).toLinearMap)=_
  rw [←J₀.adjoint_inner_right,(hN z).fderiv,hP]
  congr 1
  exact LinearMap.trace_comp_comm' J₀.adjoint.toLinearMap ((fderiv ℝ f (A z)).comp J₀).toLinearMap

/-- A normalized current is literal restricted DΘ K; use the native skew rule without differentiating the velocity flow itself. -/
theorem through {m d : ℕ} (P : ArraySpace m d→L[ℝ]W) (J₀ : Z→L[ℝ]W)
    (hP : P.comp P.adjoint=J₀.comp J₀.adjoint) (b : W) (F : W→W→L[ℝ]W) (hF : ContDiff ℝ 2 F)
    (k : I) (θ : Z→ℝ) (hθ : ContDiff ℝ 2 θ) (S : J→J→Z→ℝ)
    (hS : ∀i j,Differentiable ℝ (S i j)) (hSk : ∀i j z,S i j z= -(S j i z))
    (hread : ∀i z,F (b+J₀ z) (J₀ (basisDir i)) k=∑j,partialD j θ z*S j i z)
    (v : Z→Z) (hv : ∀z,v z=∑i,divergence (S i) z • basisDir i) (z : Z) :
    gauss F P k (b+J₀ z) (J₀ z)=fderiv ℝ θ z (v z) := by
  rw [coordinates P J₀ hP b F hF k z]
  change noiseDiv univ _ z=_
  rw [show (fun i y=>F (b+J₀ y) (J₀ (basisDir i)) k)=(fun i y=>∑j,partialD j θ y*S j i y) from funext (fun i=>funext (hread i))]
  rw [noiseDiv_skew_pullback univ S θ z hθ.contDiffAt (fun a _ j _=>hS a j z) (fun a _ j _=>hSk a j z),hv,map_sum]
  simp only [map_smul,smul_eq_mul]
  apply sum_congr rfl
  intro j _
  exact mul_comm _ _
end
end ColdStartV13.VisitCoefficientSkewCoordinates
#print axioms ColdStartV13.VisitCoefficientSkewCoordinates.through


