import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.L2Space

namespace ColdStartV13.VisitTerminalBetaMomentumRieszPort
open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped ENNReal
noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The actual physical observation column, with all retained position
and side components fixed. It introduces no norm factor. -/
def col : E→L[ℝ]X×E := (0 : E→L[ℝ]X).prod (ContinuousLinearMap.id ℝ E)

def score (L : X×E→ℝ) (z : X×E) : E :=
  (toDual ℝ E).symm ((fderiv ℝ L z).comp col)

theorem dual (L : X×E→ℝ) (z : X×E) :
    toDual ℝ E (score L z)=(fderiv ℝ L z).comp col :=
  (toDual ℝ E).apply_symm_apply _

/-- Test the differentiated same-law log only against its exact
momentum column. The frozen-side score equals the physical Riesz
representative before either conditional averaging or a cutoff. -/
theorem derivative (L : X×E→ℝ) (z : X×E) (q : E) :
    fderiv ℝ L z (col q)=inner ℝ (score L z) q := by
  exact congrArg (fun D : E→L[ℝ]ℝ=>D q) (dual L z).symm

theorem slice (L : X×E→ℝ) (z : X×E) (hL : DifferentiableAt ℝ L z) :
    score L z=gradient (fun o=>L (z.1,o)) z.2 := by
  have h : HasFDerivAt (fun o : E=>(z.1,o)) (col (X:=X)) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have e := (hL.hasFDerivAt.comp z.2 h).fderiv
  change fderiv ℝ (fun o=>L (z.1,o)) z.2=(fderiv ℝ L z).comp col at e
  exact congrArg ((toDual ℝ E).symm) e.symm

/-- Exact L² port from the proved physical conditional momentum score
to the derivative map required for the noncompact entropy test. -/
theorem L2 [MeasurableSpace (X×E)] (μ : Measure (X×E)) (L : X×E→ℝ)
    (h : MemLp (score L) 2 μ) :
    MemLp (fun z=>(fderiv ℝ L z).comp col) 2 μ := by
  have e : (fun z=>(fderiv ℝ L z).comp col)=
      (toDual ℝ E).toLinearIsometry.toContinuousLinearMap ∘ score L := by
    funext z
    exact (dual L z).symm
  rw [e]
  exact h.continuousLinearMap_comp _

end
end ColdStartV13.VisitTerminalBetaMomentumRieszPort
#print axioms ColdStartV13.VisitTerminalBetaMomentumRieszPort.derivative
#print axioms ColdStartV13.VisitTerminalBetaMomentumRieszPort.slice
#print axioms ColdStartV13.VisitTerminalBetaMomentumRieszPort.L2
