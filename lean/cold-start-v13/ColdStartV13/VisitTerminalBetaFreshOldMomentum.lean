import ColdStartV13.VisitTerminalBetaPaddedFreshRows
import ColdStartV13.VisitTerminalOriginalPhaseVectors

namespace ColdStartV13.VisitTerminalBetaFreshOldMomentum
open WithLp Real ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalPaddedFrame (C ax axread)
open ColdStartV13.VisitTerminalComplementLift (vec lift)
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitTerminalOriginalRead (bank)
open ColdStartV13.VisitTerminalFrozenSide (slot)
open ColdStartV13.VisitTerminalNativeLikelihood (bc bx)
open ColdStartV13.VisitTerminalOriginalMarks (dirB bx_eq raw)
open ColdStartV13.VisitTerminalNativePacking (unpack)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum momentum_test)
open ColdStartV13.VisitPostChartFourthTransport (absScore)
noncomputable section
variable {m d : ℕ}

private def old (r : C m) : vec (Fin (m+1)) := toLp 2 (fun i=>r (some i))

private theorem column (r : C m) (q : Space d) :
    ((bc m d).symm (dirB r q)).1=(0,lift (old r) q) := by
  rw [bx_eq]
  apply Prod.ext
  · rfl
  · ext ij
    change inner ℝ r (ax (some ij.1)) * q ij.2=r (some ij.1)*q ij.2
    rw [real_inner_comm (ax (some ij.1)) r,axread]

private theorem pack_col (r : C m) (q : Space d) :
    ColdStartV13.VisitTerminalBPPaddedMomentum.pack m d (toLp 2 (lift (old r) q,r none • q))=
      lift r q := by
  ext i
  rcases i with ⟨i,j⟩
  cases i <;> rfl

/-- The named true Fresh terminal momentum mark is the same scalar
tested gradient and Gaussian row correction on the literal old
physical coefficient restriction. Both G₀ and G are untouched at
this old score evaluation; the formula specifies the common mark. -/
theorem actual (f : State d (m+1)→ℝ) (z : State d (m+1)) (r : C m) (q : Space d) :
    inner ℝ (momentum f r z) q =
      absScore f z (0,lift (old r) q)+inner ℝ q ((lift (old r)).adjoint z.2) := by
  rw [momentum_test,raw,column]
  have hslot : slot r (z,0)=bank m d ((z,0),0) r := rfl
  rw [←hslot,←VisitTerminalBetaPaddedFreshRows.actual r (z,0)]
  have hA := (lift (J:=Fin d) r).adjoint_inner_right q
    (ColdStartV13.VisitTerminalBPPaddedMomentum.pack m d (toLp 2 (z.2,(0:Space d))))
  have hB := (lift (J:=Fin d) (old r)).adjoint_inner_right q z.2
  rw [hA,hB,←pack_col r q,LinearIsometryEquiv.inner_map_map,WithLp.prod_inner_apply]
  change _+ (inner ℝ (lift (old r) q) z.2+inner ℝ (r none • q) (0:Space d))=_
  rw [inner_zero_right,add_zero]

end
end ColdStartV13.VisitTerminalBetaFreshOldMomentum
#print axioms ColdStartV13.VisitTerminalBetaFreshOldMomentum.actual
