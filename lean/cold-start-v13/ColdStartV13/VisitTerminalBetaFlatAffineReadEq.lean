import ColdStartV13.VisitTerminalBetaFlatWeakFrame
import ColdStartV13.VisitTerminalBetaGaussianJet

namespace ColdStartV13.VisitTerminalBetaFlatAffineReadEq
open Real ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalComplementLift (vec lift)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (Tape line read line_apply read_apply)
open ColdStartV13.VisitTerminalBetaReadVelocity (row)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath)
open ColdStartV13.VisitTerminalBetaGaussianJet (center var)
noncomputable section
variable {I J Y : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem lift_linear (e d₀ : vec I) (b a : ℝ) (q : vec J) :
    lift (b • e+a • d₀) q=b • lift e q+a • lift d₀ q := by
  ext ij
  change (b*e ij.1+a*d₀ ij.1)*q ij.2=b*(e ij.1*q ij.2)+a*(d₀ ij.1*q ij.2)
  ring

theorem adjoint_row (e d₀ : vec I) (b : ℝ) (x : vec (I×J)) :
    (lift (J:=J) (row e d₀ b)).adjoint x =
      center ((lift (J:=J) e).adjoint x,(lift (J:=J) d₀).adjoint x) b := by
  apply ext_inner_left ℝ
  intro q
  have h (a : vec I) : inner ℝ q ((lift (J:=J) a).adjoint x)=inner ℝ (lift a q) x :=
    (lift (J:=J) a).adjoint_inner_right q x
  change inner ℝ q ((lift (b • e+(b⁻¹-b) • d₀)).adjoint x)=
    inner ℝ q (b • (lift e).adjoint x+(b⁻¹-b) • (lift d₀).adjoint x)
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,h,h,h,
    lift_linear,inner_add_left,real_inner_smul_left,real_inner_smul_left]

/-- Literal equality between the normalized affine moving Gaussian
render used in ScheduledSignedHaar and the flat same-law read used
for the weak beta tests. Both Y,N and the fresh G are unchanged. -/
theorem actual (n e d₀ : vec I) (b χ : ℝ)
    (he : inner ℝ e e=1) (hd : inner ℝ d₀ d₀=χ) (hE : inner ℝ e d₀=0)
    (x : Tape Y I J) :
    read n (betaPath e d₀ b) x =
      ((x.1.1,(lift (J:=J) n).adjoint x.1.2),
        center ((lift (J:=J) e).adjoint x.1.2,(lift (J:=J) d₀).adjoint x.1.2) b+
          sqrt (var χ b) • x.2) := by
  have hD : inner ℝ d₀ e=0 := (real_inner_comm e d₀).trans hE
  have hV : var χ b=1-inner ℝ (row e d₀ b) (row e d₀ b) := by
    dsimp only [var,row]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      he,hd,hE,hD]
    ring
  rw [read_apply,line_apply]
  change ((x.1.1,(lift n).adjoint x.1.2),(lift (row e d₀ b)).adjoint x.1.2+
      sqrt (1-inner ℝ (row e d₀ b) (row e d₀ b)) • x.2)=_
  rw [adjoint_row,←hV]

end
end ColdStartV13.VisitTerminalBetaFlatAffineReadEq
#print axioms ColdStartV13.VisitTerminalBetaFlatAffineReadEq.actual
