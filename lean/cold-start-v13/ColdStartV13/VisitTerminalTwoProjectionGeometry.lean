import ColdStartV13.VisitStackSameFibre
import ColdStartV13.GibbsLowerCurvatureLogSobolev
import Mathlib.Analysis.Convex.Strong

namespace ColdStartV13.VisitTerminalTwoProjectionGeometry
open Set ContinuousLinearMap
open scoped ContDiff
noncomputable section
variable {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup O] [NormedSpace ℝ O]

/-- The second projection uses x=Y+cN. For the Gaussian
reference of the discarded N, the drift acts on the smoothed
position through this exact affine inverse. -/
def unshift (c : ℝ) (x : E) : E→ᵃ[ℝ]E :=
  (AffineMap.const ℝ E x) - c • (AffineMap.id ℝ E)

theorem unshift_apply (c : ℝ) (x n : E) : unshift c x n=x-c • n := rfl

theorem discarded_reference_curvature {V : E→ℝ} (hV : ConvexOn ℝ univ V)
    (c : ℝ) (x : E) :
    StrongConvexOn univ (1:ℝ) (fun n : E=>V (x-c • n)+(1/2)*‖n‖^2) := by
  rw [strongConvexOn_iff_convex]
  have hC : ConvexOn ℝ univ (V ∘ unshift c x) := by
    have hh := hV.comp_affineMap (unshift c x)
    simpa only [preimage_univ] using hh
  have key : (fun n : E=>V (x-c • n)+(1/2)*‖n‖^2-1/(2:ℝ)*‖n‖^2) =
      V ∘ unshift c x := by
    funext n
    change V (x-c • n)+(1/2)*‖n‖^2-1/(2:ℝ)*‖n‖^2=V (x-c • n)
    ring
  rw [key]
  exact hC

/-- The genuine joint log likelihood after the shear has discarded
N-score u_N-c u_0. The mark and its old position are evaluated on
the same input, not on two different conditional versions. -/
theorem discarded_relative_score (L : E×(E×O)→ℝ) (c : ℝ) (x n : E) (o : O)
    (hL : DifferentiableAt ℝ L (x-c • n,n,o)) :
    fderiv ℝ (fun w : E=>L (x-c • w,w,o)) n =
      (fderiv ℝ L (x-c • n,n,o)).comp
        (((-c) • ContinuousLinearMap.id ℝ E).prod
          ((ContinuousLinearMap.id ℝ E).prod (0:E→L[ℝ]O))) := by
  let A := (((-c) • ContinuousLinearMap.id ℝ E).prod
    ((ContinuousLinearMap.id ℝ E).prod (0:E→L[ℝ]O)))
  have h₁ : HasFDerivAt (fun w : E=>x-c • w) ((-c) • ContinuousLinearMap.id ℝ E) n := by
    have h := ((hasFDerivAt_id (𝕜:=ℝ) n).const_smul c).const_sub x
    change HasFDerivAt (fun w : E=>x-c • w) (-(c • ContinuousLinearMap.id ℝ E)) n at h
    rw [neg_smul]
    exact h
  have h₂ : HasFDerivAt (fun w : E=>(w,o)) ((ContinuousLinearMap.id ℝ E).prod 0) n :=
    (hasFDerivAt_id (𝕜:=ℝ) n).prodMk (hasFDerivAt_const o n)
  have hJ : HasFDerivAt (fun w : E=>(x-c • w,w,o)) A n := h₁.prodMk h₂
  exact (hL.hasFDerivAt.comp n hJ).fderiv

theorem discarded_relative_score_apply (L : E×(E×O)→ℝ) (c : ℝ) (x n : E) (o : O)
    (hL : DifferentiableAt ℝ L (x-c • n,n,o)) (u : E) :
    fderiv ℝ (fun w : E=>L (x-c • w,w,o)) n u =
      fderiv ℝ L (x-c • n,n,o) (0,u,0)-c*fderiv ℝ L (x-c • n,n,o) (u,0,0) := by
  rw [discarded_relative_score L c x n o hL]
  change fderiv ℝ L (x-c • n,n,o) ((-c) • u,u,0)=_
  have he : ((-c) • u,u,(0:O))=(0,u,(0:O))+(-c) • (u,0,(0:O)) := by simp
  rw [he,map_add,map_smul,smul_eq_mul]
  ring

#print axioms discarded_reference_curvature
#print axioms discarded_relative_score_apply
end
end ColdStartV13.VisitTerminalTwoProjectionGeometry
