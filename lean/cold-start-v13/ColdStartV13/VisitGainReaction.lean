import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Direct terms in v13 (pair-column). The position potential sees
`X + dᵀ A'`, and the Gaussian momentum potential has identity Hessian.
The spare projection is `1/rβ` times its coordinate. -/
namespace ColdStartV13.VisitGainReaction
open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Topology

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]

theorem reference_position_reaction (force : E → E) (d : A →L[ℝ] E)
    (X : E) (moving : ℝ → A) (v : A) (H : E →L[ℝ] E) (t : ℝ)
    (hForce : HasFDerivAt force H (X + d (moving t)))
    (hMove : HasDerivAt moving v t) :
    HasDerivAt (fun s => force (X + d (moving s))) (H (d v)) t := by
  exact hForce.comp_hasDerivAt t
    (((d.hasFDerivAt.comp_hasDerivAt t hMove)).const_add X)

theorem spare_cancellation (r rdot z : ℝ) (hr : r ≠ 0) :
    (-rdot / r^2) * (r*z) + (rdot*z)/r = 0 := by
  field_simp
  ring

theorem gain_direct_reaction (H : E →L[ℝ] E) (d : A →L[ℝ] E)
    (U z RV : E) (v : A) (r rdot : ℝ) (hr : r ≠ 0)
    (hRV : RV = rdot • z) :
    ⟪U, (-rdot/r^2) • (r • z)⟫_ℝ +
      ⟪z, H (d v)⟫_ℝ + ⟪U, r⁻¹ • RV⟫_ℝ = ⟪z, H (d v)⟫_ℝ := by
  rw [hRV]
  simp only [real_inner_smul_right]
  field_simp
  ring

/-- Exact linearization of the actual gain velocity
`w(A)=ṁ z(mᵀ A)`. In the manuscript `m` is the normalized
observation times β, so `Q` is exactly `D_V z/β`. -/
theorem gain_velocity_array_derivative (m : A →L[ℝ] E) (mDot : E →L[ℝ] A)
    (z : E → E) (Q : E →L[ℝ] E) (x : A)
    (hz : HasFDerivAt z Q (m x)) :
    HasFDerivAt (fun y => mDot (z (m y))) (mDot.comp (Q.comp m)) x :=
  mDot.hasFDerivAt.comp x (hz.comp x m.hasFDerivAt)

/-- Since the moving observation column has constant norm, its
instantaneous direction is orthogonal to the observed column. A mark
depending only on the observed row is constant along this direction,
even before differentiability of that mark is considered. -/
theorem observed_mark_constant_along_gain_direction {F : Type*}
    (m : A →L[ℝ] E) (mDot : E →L[ℝ] A) (Q : E → F)
    (hOrth : m.comp mDot = 0) (x : A) (v : E) (ε : ℝ) :
    Q (m (x + ε • mDot v)) = Q (m x) := by
  have h0 : m (mDot v) = 0 := by
    simpa using congrArg (fun L : E →L[ℝ] E => L v) hOrth
  simp [map_add, map_smul, h0]

/-- Coefficient of the correction to the material row adjoint:
`N (Dw)ᵀ = N m Q ṁᵀ`. For the actual Gaussian score, symmetry
of `Q` follows from its posterior covariance formula. -/
theorem gain_velocity_adjoint_correction {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace A]
    (m : A →L[ℝ] E) (mDot : E →L[ℝ] A)
    (Q : E →L[ℝ] E) (N : A →L[ℝ] F)
    (hQ : ContinuousLinearMap.adjoint Q = Q) :
    N.comp (ContinuousLinearMap.adjoint (mDot.comp (Q.comp m))) =
      N.comp ((ContinuousLinearMap.adjoint m).comp
        (Q.comp (ContinuousLinearMap.adjoint mDot))) := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hQ,
    ContinuousLinearMap.comp_assoc]

/-- Constant length of the moving column, derived from the literal
source spare radius, rather than assumed as a derivative equation. -/
theorem gain_source_column_orthogonal (η : ℝ → A) (ηdot : A)
    {β t : ℝ} (hη : HasDerivAt η ηdot t) (hRes : 0 < β^2 - ‖η t‖^2) :
    let r : ℝ → ℝ := fun s => Real.sqrt (β^2 - ‖η s‖^2)
    let rdot := -inner ℝ (η t) ηdot / r t
    HasDerivAt r rdot t ∧ inner ℝ (η t) ηdot + r t * rdot = 0 := by
  dsimp
  have hroot : 0 < Real.sqrt (β^2-‖η t‖^2) := Real.sqrt_pos.2 hRes
  have hd : HasDerivAt (fun s => β^2 - ‖η s‖^2) (-(2*inner ℝ (η t) ηdot)) t := by
    simpa only [zero_sub] using hη.norm_sq.const_sub (β^2)
  constructor
  · apply (hd.sqrt hRes.ne').congr_deriv
    field_simp
  · field_simp
    ring

end ColdStartV13.VisitGainReaction
