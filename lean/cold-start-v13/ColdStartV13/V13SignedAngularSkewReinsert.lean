import ColdStartV13.V13SignedAngularSkewRule
import ColdStartV13.GaussianHilbertSchmidt
open Set Filter Finset InnerProductSpace MeasureTheory
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularSkewRule
namespace ColdStartV13.SignedAngularSkewReinsert
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "W" => V ι
local notation "E" => V κ
local notation "R" => W→L[ℝ]W

theorem one_vector (x:W) : ∑ i:ι,x i • basisDir i=x := by
  apply PiLp.ext
  intro k
  let M:W→L[ℝ]ℝ:=EuclideanSpace.proj k
  change M (∑ i:ι,x i • basisDir i)=M x
  rw [map_sum]
  simp [M,basisDir]

def entries (K:W→R) (i j:ι) (w:W):ℝ:=K w (basisDir j) i

theorem exact_column (K:W→R) (w:W) (i:ι):
    skewCol univ (entries K) i w=K w (basisDir i):=one_vector _

theorem skew_entries (K:R) (hK:K.adjoint=-K) (i j:ι) :
    K (basisDir j) i= -(K (basisDir i) j) := by
  have h:=ContinuousLinearMap.adjoint_inner_left K (basisDir j) (basisDir i)
  rw [hK] at h
  have h':inner ℝ (basisDir i) (K (basisDir j))=inner ℝ (K (basisDir j)) (basisDir i):=real_inner_comm _ _
  rw [h'] at h
  simpa [basisDir,EuclideanSpace.inner_single_right] using h.symm

theorem vec_of_rows (K:W→R) (w:W) (hK:DifferentiableAt ℝ K w):
    (∑ j:ι,noiseDiv univ (entries K j) w • basisDir j)=
      vectorDiv univ (fun i p=>K p (basisDir i)) w := by
  let U:=fun (i:ι)(p:W)=>K p (basisDir i)
  have hD(i:ι):DifferentiableAt ℝ (U i) w:=hK.clm_apply (differentiableAt_const _)
  have he(i:ι):(vectorDiv univ U w) i=noiseDiv univ (entries K i) w:=
    vectorDiv_coord univ U w (fun i _=>hD i) i
  simpa only [he] using one_vector (vectorDiv univ U w)

/-- The exact variable-field step in the signed calibration. Move the
actual inverse outside the divergence back into its skew matrix,
without creating an extra commutator or any scalar dimension factor. -/
theorem inverse_skew_reinsert (Y:W→W) (J K:W→R) (w:W)
    (hY:ContDiffAt ℝ 2 Y w)
    (hK:DifferentiableAt ℝ K w)
    (hSkew:(K w).adjoint= - K w)
    (hJ:(J w).comp (fderiv ℝ Y w)=ContinuousLinearMap.id ℝ W) :
    J w (vectorDiv univ (fun i p=>fderiv ℝ Y p (K p (basisDir i))) w)=
      vectorDiv univ (fun i p=>K p (basisDir i)) w := by
  have hs(j i:ι):DifferentiableAt ℝ (entries K j i) w:=
    (EuclideanSpace.proj j:W→L[ℝ]ℝ).differentiableAt.comp w (hK.clm_apply (differentiableAt_const _))
  have hsk(j i:ι):entries K j i w= -entries K i j w:=skew_entries (K w) hSkew j i
  have h:=inverse_noiseDiv_skew_left univ (entries K) Y w (J w) hJ hY
    (fun j _ i _=>hs j i) (fun j _ i _=>hsk j i)
  simpa only [exact_column,vec_of_rows K w hK] using h
end
end ColdStartV13.SignedAngularSkewReinsert
#print axioms ColdStartV13.SignedAngularSkewReinsert.inverse_skew_reinsert

