import ColdStartV13.ImplicitRowBlockHessian

namespace ColdStartV13.VisitStackBlockReferenceCap
open Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
noncomputable section
universe u
variable {B I : Type u} [Fintype B] [Fintype I]

/-- Orthogonal block projection decomposes the native Euclidean
energy exactly. This prevents a within-block dimension penalty
when the actual error feeds back through the stack. -/
theorem project_energy (w : V (B×I)) :
    (∑ b, ‖projectBlock b w‖^2)=‖w‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,projectBlock_apply,Fintype.sum_prod_type]

/-- Uniform actual curvature bound on each shared spatial block
transfers without a new slot-dependent coefficient. -/
theorem reference_bound (H : (I→ℝ)→ℝ) {M : ℝ}
    (h : ∀ x,H x≤M*‖WithLp.toLp 2 x‖^2) (w : V (B×I)) :
    blockReference H (fun j=>w j)≤M*‖w‖^2 := by
  unfold blockReference
  rw [←project_energy w,mul_sum]
  apply Finset.sum_le_sum
  intro b _
  have eq : WithLp.toLp 2 (fun i=>w (b,i))=projectBlock b w := by
    apply PiLp.ext
    intro i
    exact (projectBlock_apply b w i).symm
  exact (h _).trans_eq (by rw [eq])

#print axioms reference_bound
end
end ColdStartV13.VisitStackBlockReferenceCap
