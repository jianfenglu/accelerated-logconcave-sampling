import ColdStartV13.VisitTerminalOriginalPhaseVectors
import ColdStartV13.VisitCoefficientFreshRefresh

namespace ColdStartV13.VisitStackAuxiliaryTerminalLDIR
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalOriginalRead
open ColdStartV13.VisitTerminalNativeLikelihood (bc bx)
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitTerminalOriginalMarks ColdStartV13.VisitTerminalOriginalPhaseVectors
open ColdStartV13.VisitPostChartFourthTransport
open scoped RealInnerProductSpace
noncomputable section

theorem old_direction {m d : ℕ} (η : Fin m→ℝ) (q : Space d) :
    ((bc m d).symm (dirB (ldir η) q)).1=
      ((0:Space d),port (Fin.last m) ((rho η)⁻¹ • q)) := by
  rw [bx_eq]
  refine Prod.ext rfl ?_
  ext k
  rcases k with ⟨j,i⟩
  change (inner ℝ (ldir η) (ax (some j)) • q) i =
    (port (Fin.last m) ((rho η)⁻¹ • q)) (j,i)
  have hx : inner ℝ (ldir η) (ax (some j))=if j=Fin.last m then (rho η)⁻¹ else 0 := by
    rw [real_inner_comm]
    unfold ldir sp gs
    rw [inner_sub_right,real_inner_smul_right,axes,axes]
    simp only [Option.some.injEq,reduceCtorEq,ite_false,sub_zero]
    split <;> simp
  rw [hx]
  by_cases hj : j=Fin.last m
  · subst j
    simp [port,lift_apply]
  · simp [port,lift_apply,hj]

theorem old_bank {m d : ℕ} (η : Fin m→ℝ) (x : State d (m+1)) :
    bank m d ((x,0),0) (ldir η)=(rho η)⁻¹ • peek (Fin.last m) x := by
  unfold ldir sp gs
  rw [map_sub,map_smul,read_col,read_col]
  change (rho η)⁻¹ • peek (Fin.last m) x-0=_
  rw [sub_zero]

/-- The old ldir test used by the terminal endpoint is exactly the
spare-normalized conditional momentum mark. Its gs subtraction
vanishes on the old bank and is never silently added to the law. -/
theorem actual {m d : ℕ} (f : State d (m+1)→ℝ) (η : Fin m→ℝ)
    (x : State d (m+1)) (q : Space d) :
    ⟪momentum f (ldir η) x,q⟫_ℝ =
      (rho η)⁻¹*(absScore f x (0,port (Fin.last m) q)+⟪peek (Fin.last m) x,q⟫_ℝ) := by
  rw [momentum_test,raw,old_direction,old_bank]
  have hS : ((0:Space d),port (Fin.last m) ((rho η)⁻¹ • q)) =
      (rho η)⁻¹ • ((0:Space d),port (Fin.last m) q) := by simp
  rw [hS,map_smul,smul_eq_mul,real_inner_smul_right,real_inner_comm q (peek (Fin.last m) x),mul_add]
end
end ColdStartV13.VisitStackAuxiliaryTerminalLDIR
#print axioms ColdStartV13.VisitStackAuxiliaryTerminalLDIR.actual
