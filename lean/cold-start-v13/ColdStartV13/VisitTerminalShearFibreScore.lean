import ColdStartV13.VisitTerminalShearReferenceLaw
import ColdStartV13.VisitTerminalTwoProjectionGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ColdStartV13.VisitTerminalShearFibreScore
open Real ContinuousLinearMap
open ColdStartV13.VisitTerminalShearReferenceLaw ColdStartV13.VisitTerminalTwoProjectionGeometry
open scoped ContDiff
noncomputable section
variable {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup O] [NormedSpace ℝ O]

def fibreDensity (f : E×(E×O)→ℝ) (c : ℝ) (x : E) (o : O) (Z : ℝ) (n : E) : ℝ :=
  f (x-c • n,n,o)/Z

/-- Ignore only factors constant along discarded N. The relative
log may omit the O₀ reference Gaussian because it does not affect this
physical derivative. -/
def relativeJoint (f : E×(E×O)→ℝ) (V : E→ℝ) (z : E×(E×O)) : ℝ :=
  log (f z)+V z.1+(1/2)*‖z.2.1‖^2

/-- The exact LSI cost of the normalized actual fibre is the original
two-component covector u_N-c u_0, evaluated on the same old joint input
(Y,N,O₀) with Y=x−cN. The actual retained partition cancels only under
this derivative; it is never discarded from the measure. -/
theorem actual (f : E×(E×O)→ℝ) (hf : ContDiff ℝ 1 f) (hfp : ∀ z,0<f z)
    (V : E→ℝ) (hV : ContDiff ℝ 1 V) (c : ℝ) (x : E) (o : O)
    {Z : ℝ} (hZ : 0<Z) (n v : E) :
    let L := relativeJoint f V
    let y := x-c • n
    fderiv ℝ (fun m=>log (fibreDensity f c x o Z m)+potential V c x m) n v =
      fderiv ℝ L (y,n,o) (0,v,0)-c*fderiv ℝ L (y,n,o) (v,0,0) := by
  intro L y
  have hLN : DifferentiableAt ℝ L (y,n,o) := by
    have hc : ContDiff ℝ 1 L := by
      change ContDiff ℝ 1 (fun z : E×(E×O)=>log (f z)+V z.1+(1/2)*‖z.2.1‖^2)
      exact ((hf.log (fun z=>(hfp z).ne')).add (hV.comp contDiff_fst)).add
        (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)))
    exact (hc.differentiable (by norm_num)).differentiableAt
  have he : (fun m=>log (fibreDensity f c x o Z m)+potential V c x m) =
      fun m=>L (x-c • m,m,o)-log Z := by
    funext m
    unfold fibreDensity potential L relativeJoint
    rw [log_div (hfp _).ne' hZ.ne']
    ring
  rw [he,fderiv_sub_const]
  exact discarded_relative_score_apply L c x n o hLN v

end
end ColdStartV13.VisitTerminalShearFibreScore
#print axioms ColdStartV13.VisitTerminalShearFibreScore.actual
