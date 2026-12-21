import ColdStartV13.VisitTerminalBetaPathReadDerivative
import ColdStartV13.VisitTerminalBetaGaussianJet

namespace ColdStartV13.VisitTerminalBetaActualGaussianRow
open Real MeasureTheory
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitTerminalBetaRowNormal
open ColdStartV13.VisitTerminalBetaReadVelocity (row)
open ColdStartV13.VisitTerminalBetaGaussianJet (center var)
noncomputable section

variable {C S E : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ip" => inner ℝ

/-- Crucial compatibility: on the literal old d₀=e−l rows, the
normalized affine Gaussian density is exactly the law of the
already differentiated physical observed beta path, including its
full positive fresh variance. No fixed-h family is substituted. -/
theorem actual (l e n : C) (χ b : ℝ)
    (he : ip e e=1) (hl : ip l l=1+χ) (hle : ip l e=1)
    (x : Tape S C E) :
    let a := row e (e-l) b
    let z := (x.2.1 e,x.2.1 (e-l))
    var χ b=1-ip a a ∧
      read (S:=S) n (betaPath e (e-l) b) x=
        (x.1,(x.2.1 n,center z b+sqrt (var χ b) • x.2.2)) := by
  intro a z
  have hel : ip e l=1 := (real_inner_comm l e).trans hle
  have hd : ip (e-l) (e-l)=χ := by
    simp only [inner_sub_left,inner_sub_right,he,hl,hle,hel]
    ring
  have hED : ip e (e-l)=0 := by simp only [inner_sub_right,he,hel,sub_self]
  have hDE : ip (e-l) e=0 := (real_inner_comm e (e-l)).trans hED
  have hV : var χ b=1-ip a a := by
    dsimp only [var,a,row]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      he,hED,hDE,hd]
    ring
  refine ⟨hV,?_⟩
  change (x.1,(line (n,0) x,line (betaPath e (e-l) b) x))=_
  simp only [line_apply,zero_smul,add_zero]
  change (x.1,(x.2.1 n,x.2.1 a+sqrt (1-ip a a) • x.2.2))=_
  rw [←hV]
  have hCenter : x.2.1 a=center z b := by
    dsimp only [a,z,row,center]
    rw [map_add,map_smul,map_smul]
  rw [hCenter]

end
end ColdStartV13.VisitTerminalBetaActualGaussianRow
#print axioms ColdStartV13.VisitTerminalBetaActualGaussianRow.actual
