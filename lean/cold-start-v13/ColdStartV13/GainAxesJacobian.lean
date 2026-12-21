import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Read the actual derivative of an endpoint's center/noise Jacobian
from its mixed Fréchet tensor, with the path derivative in slot 0. -/
namespace ColdStartV13.GainAxesJacobian

noncomputable section
variable {E W Z F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual centered moving-Jacobian derivative, for arbitrary
fixed coordinate injections (including one center and one noise). -/
theorem fderiv_read_jacobian (f : E→F) (hf : ContDiff ℝ 2 f)
    (c : E) (N : W→L[ℝ]E) (L : Z→L[ℝ]E) (w h : W) (z : Z) :
    fderiv ℝ (fun u => fderiv ℝ (fun v=>f (c+N u+L v)) 0) w h z =
      iteratedFDeriv ℝ 2 f (c+N w) ![N h,L z] := by
  let P := fun u : W=>c+N u
  have hP : HasFDerivAt P N w := N.hasFDerivAt.const_add c
  have hread (u : W) : fderiv ℝ (fun v=>f (c+N u+L v)) 0 =
      (fderiv ℝ f (P u)).comp L := by
    have hQ : HasFDerivAt (fun v : Z=>c+N u+L v) L 0 :=
      L.hasFDerivAt.const_add (c+N u)
    have hd := (hf.differentiable (by norm_num) (c+N u+L 0)).hasFDerivAt.comp 0 hQ
    simpa [P,Function.comp_def] using hd.fderiv
  simp_rw [hread]
  have hD : DifferentiableAt ℝ (fderiv ℝ f) (P w) :=
    ((hf.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero) _
  have hL : HasFDerivAt (fun _ : W=>L) 0 w := hasFDerivAt_const (𝕜:=ℝ) L w
  have hh := (hD.hasFDerivAt.comp w hP).clm_comp hL
  change fderiv ℝ (fun u => ((fderiv ℝ f) ∘ P) u |>.comp L) w h z = _
  rw [hh.fderiv,iteratedFDeriv_two_apply]
  simp [P]

end
end ColdStartV13.GainAxesJacobian
