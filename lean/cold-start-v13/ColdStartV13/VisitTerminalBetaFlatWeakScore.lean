import ColdStartV13.VisitTerminalBetaFlatWeakFrame
import ColdStartV13.VisitTerminalGaussianScore

namespace ColdStartV13.VisitTerminalBetaFlatWeakScore
open Real ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalComplementLift (vec lift)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (Tape dir line line_apply)
open ColdStartV13.VisitComplementDensity (stdDensity pairDensity stdDensity_pos stdDensity_contDiff)
noncomputable section
variable {I J Y : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The directional old relative momentum score on the actual
flattened physical Haar tape. Only the row chosen by the original
terminal geometry is varied. -/
def source (f : Y×vec (I×J)→ℝ) (x : Tape Y I J) (r : vec I) (q : vec J) : ℝ :=
  fderiv ℝ (log ∘ f) x.1 (0,lift r q)+inner ℝ q ((lift r).adjoint x.1.2)

/-- The one true independent fresh Gaussian cancels its own momentum
reference under the exact moving-row test. The old density is the
same scalar density used in the normalized physical Haar marginal. -/
theorem cancel (f : Y×vec (I×J)→ℝ) (hf : Differentiable ℝ f) (hp : ∀x,0<f x)
    (x : Tape Y I J) (a : vec I×ℝ) (q : vec J) :
    fderiv ℝ (log ∘ pairDensity f) x (dir a q)+inner ℝ q (line a x)=source f x a.1 q := by
  let X := Y×vec (I×J)
  let G := vec J
  let P := ContinuousLinearMap.fst ℝ X G
  let Q := ContinuousLinearMap.snd ℝ X G
  let F := log ∘ f
  let N := fun u : G=>log (stdDensity u)
  have hEq : log ∘ pairDensity f=(F ∘ P)+(N ∘ Q) := by
    funext z
    exact log_mul (hp z.1).ne' (stdDensity_pos z.2).ne'
  have hF : HasFDerivAt (F ∘ P) ((fderiv ℝ F (P x)).comp P) x :=
    ((hf.log (fun z=>(hp z).ne') (P x)).hasFDerivAt).comp x P.hasFDerivAt
  have hN : HasFDerivAt (N ∘ Q) ((fderiv ℝ N (Q x)).comp Q) x :=
    ((((stdDensity_contDiff (E:=G)).log (fun z=>(stdDensity_pos z).ne')).differentiable
      (by norm_num) (Q x)).hasFDerivAt).comp x Q.hasFDerivAt
  rw [hEq,(hF.add hN).fderiv,line_apply]
  change (fderiv ℝ F x.1 (0,lift a.1 q)+fderiv ℝ N x.2 (a.2 • q))+
    inner ℝ q ((lift a.1).adjoint x.1.2+a.2 • x.2) =
    fderiv ℝ F x.1 (0,lift a.1 q)+inner ℝ q ((lift a.1).adjoint x.1.2)
  rw [show N=(fun u : G=>log (stdDensity u)) from rfl,
    VisitTerminalGaussianScore.log_normal,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm x.2 q]
  ring

end
end ColdStartV13.VisitTerminalBetaFlatWeakScore
#print axioms ColdStartV13.VisitTerminalBetaFlatWeakScore.cancel
