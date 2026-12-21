import ColdStartV13.VisitTerminalBetaFlatWeakScore

namespace ColdStartV13.VisitTerminalBetaFlatWeakMark
open Real ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalComplementLift (vec lift)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (Tape dir line)
open ColdStartV13.VisitTerminalBetaFlatWeakScore (source)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitTerminalBetaRowNormal (betaSpeed)
noncomputable section
variable {I J Y : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem lift_sub_smul (l h : vec I) (a : ℝ) (q : vec J) :
    lift (l-a • h) q=lift l q-a • lift h q := by
  ext ij
  change (l ij.1-a*h ij.1)*q ij.2=l ij.1*q ij.2-a*(h ij.1*q ij.2)
  ring

theorem source_sub_smul (f : Y×vec (I×J)→ℝ) (x : Tape Y I J)
    (l h : vec I) (a : ℝ) (q : vec J) :
    source f x (l-a • h) q=source f x l q-a*source f x h q := by
  let D := fderiv ℝ (log ∘ f) x.1
  change D (0,lift (l-a • h) q)+inner ℝ q ((lift (l-a • h)).adjoint x.1.2)=
    (D (0,lift l q)+inner ℝ q ((lift l).adjoint x.1.2))-
      a*(D (0,lift h q)+inner ℝ q ((lift h).adjoint x.1.2))
  have hAdj (u : vec I) :
      inner ℝ q ((lift (J:=J) u).adjoint x.1.2)=inner ℝ (lift u q) x.1.2 :=
    (lift (J:=J) u).adjoint_inner_right q x.1.2
  rw [hAdj (l-a • h),hAdj l,hAdj h,lift_sub_smul,inner_sub_left,real_inner_smul_left]
  rw [show ((0:Y),lift l q-a • lift h q)=(0,lift l q)-a • (0,lift h q) by simp,
    map_sub,map_smul,smul_eq_mul]
  ring

/-- The raw mark in the moving diagonal weak β derivative is precisely
z₁−β⁻²F on the original flattened physical tape. The fresh density
contribution cancels once, rather than being silently discarded. -/
theorem actual (f : Y×vec (I×J)→ℝ) (hf : Differentiable ℝ f) (hp : ∀x,0<f x)
    (l e : vec I) (b : ℝ) (q : vec J) (x : Tape Y I J) :
    let v := betaSpeed e (e-l) b
    source f x l q-(b^2)⁻¹*source f x (e-l) q=
      fderiv ℝ (log ∘ pairDensity f) x (dir v q)+inner ℝ q (line v x) := by
  intro v
  rw [VisitTerminalBetaFlatWeakScore.cancel f hf hp]
  have h : v.1=l-(b^2)⁻¹ • (e-l) := by
    change e-(1+(b^2)⁻¹) • (e-l)=_
    ext i
    change e i-(1+(b^2)⁻¹)*(e i-l i)=l i-(b^2)⁻¹*(e i-l i)
    ring
  rw [h,source_sub_smul]

end
end ColdStartV13.VisitTerminalBetaFlatWeakMark
#print axioms ColdStartV13.VisitTerminalBetaFlatWeakMark.actual
