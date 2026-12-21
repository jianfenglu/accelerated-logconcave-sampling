import ColdStartV13.ClockWeightedDivergence
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-! Exact Euclidean divergence of a vector-field bracket. This is the
second-derivative cancellation behind material transport of a row adjoint. -/
namespace ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.ClockWeightedDivergence
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def bracket (V W : E→E) (x : E) : E := fderiv ℝ W x (V x)-fderiv ℝ V x (W x)

def traceOp : (E→L[ℝ]E)→L[ℝ]ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A : E→L[ℝ]E => LinearMap.trace ℝ E A.toLinearMap
      map_add' := fun A B => (LinearMap.trace ℝ E).map_add A.toLinearMap B.toLinearMap
      map_smul' := fun c A => (LinearMap.trace ℝ E).map_smul c A.toLinearMap }

theorem divergence_deriv (F : E→E) (hf : ContDiff ℝ 2 F) (x v : E) :
    fderiv ℝ (divergence F) x v = traceOp (fderiv ℝ (fderiv ℝ F) x v) := by
  let T := traceOp (E:=E)
  have hd := T.hasFDerivAt.comp x
    (((hf.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt)
  change fderiv ℝ (T ∘ fderiv ℝ F) x v = _
  rw [hd.fderiv]; rfl

omit [FiniteDimensional ℝ E] in
theorem directional_jacobian (F G : E→E) (hf : ContDiff ℝ 2 F)
    (hg : Differentiable ℝ G) (x : E) :
    fderiv ℝ (fun y => fderiv ℝ F y (G y)) x =
      (fderiv ℝ F x).comp (fderiv ℝ G x) + fderiv ℝ (fderiv ℝ F) x (G x) := by
  rw [fderiv_clm_apply ((hf.fderiv_right (m:=1) (by norm_num)).differentiable_one x) (hg x)]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  exact hf.contDiffAt.isSymmSndFDerivAt (by norm_num) v (G x)

theorem trace_commute (A B : E→L[ℝ]E) :
    traceOp (A.comp B)=traceOp (B.comp A) := LinearMap.trace_comp_comm' _ _

theorem divergence_bracket (w N : E→E) (hw : ContDiff ℝ 2 w) (hN : ContDiff ℝ 2 N) (x : E) :
    divergence (bracket w N) x =
      fderiv ℝ (divergence N) x (w x)-fderiv ℝ (divergence w) x (N x) := by
  let D (f g : E→E) := fun y => fderiv ℝ f y (g y)
  have hd (f g : E→E) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) : Differentiable ℝ (D f g) :=
    ((hf.fderiv_right (m:=1) (by norm_num)).clm_apply (hg.of_le (by norm_num))).differentiable_one
  have hb : bracket w N = D N w-D w N := rfl
  change traceOp (fderiv ℝ (bracket w N) x) = _
  rw [hb,fderiv_sub ((hd N w hN hw) x) ((hd w N hw hN) x),map_sub,
    divergence_deriv N hN,divergence_deriv w hw]
  unfold D
  rw [directional_jacobian N w hN (hw.differentiable (by norm_num)),
    directional_jacobian w N hw (hN.differentiable (by norm_num)),map_add,map_add,
    trace_commute (fderiv ℝ N x) (fderiv ℝ w x)]
  abel

def rowAdjoint (P : E→ℝ) (N : E→E) (x : E) := fderiv ℝ P x (N x)-divergence N x

/-- At fixed law, differentiating the row adjoint yields the bracket adjoint
plus the N derivative of w·∇P − div w. Uses symmetric Hessians and the exact
signed trace commutator, without any integration or test hypotheses. -/
theorem directional_row_adjoint (P : E→ℝ) (w N : E→E)
    (hP : ContDiff ℝ 2 P) (hw : ContDiff ℝ 2 w) (hN : ContDiff ℝ 2 N) (x : E) :
    fderiv ℝ (rowAdjoint P N) x (w x) =
      rowAdjoint P (bracket w N) x + fderiv ℝ (rowAdjoint P w) x (N x) := by
  have hd (f : E→E) (hf : ContDiff ℝ 2 f) : DifferentiableAt ℝ (fun y => fderiv ℝ P y (f y)) x :=
    ((hP.fderiv_right (m:=1) (by norm_num)).differentiable_one x).clm_apply
      (hf.differentiable (by norm_num) x)
  have ht (f : E→E) (hf : ContDiff ℝ 2 f) : DifferentiableAt ℝ (divergence f) x :=
    (traceOp (E:=E)).differentiableAt.comp x ((hf.fderiv_right (m:=1) (by norm_num)).differentiable_one x)
  have he (f : E→E) (hf : ContDiff ℝ 2 f) (v : E) :
      fderiv ℝ (rowAdjoint P f) x v =
        fderiv ℝ (fun y => fderiv ℝ P y (f y)) x v - fderiv ℝ (divergence f) x v := by
    exact congrArg (fun L : E→L[ℝ]ℝ => L v) ((hd f hf).hasFDerivAt.sub (ht f hf).hasFDerivAt).fderiv
  rw [he N hN,he w hw]
  unfold rowAdjoint
  have hD := (hP.fderiv_right (m:=1) (by norm_num)).differentiable_one x
  rw [divergence_bracket w N hw hN,bracket,map_sub,
    fderiv_clm_apply hD (hN.differentiable (by norm_num) x),
    fderiv_clm_apply hD (hw.differentiable (by norm_num) x)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  rw [hP.contDiffAt.isSymmSndFDerivAt (by norm_num) (N x) (w x)]
  ring
end
end ColdStartV13.VisitCoefficientLieDivergence
#print axioms ColdStartV13.VisitCoefficientLieDivergence.divergence_bracket
#print axioms ColdStartV13.VisitCoefficientLieDivergence.directional_row_adjoint
