import ColdStartV13.VisitTerminalBPPaddedMomentum
import ColdStartV13.VisitTerminalPhysicalDerivative

namespace ColdStartV13.VisitTerminalBetaPaddedFreshRows
open WithLp Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitTerminalPaddedFrame (C axread)
open ColdStartV13.VisitTerminalComplementLift (lift)
open ColdStartV13.VisitTerminalOriginalRead (bank col)
open ColdStartV13.VisitTerminalFrozenSide (Z slot erase)
noncomputable section

/-- Literal same old full-array read in the two true terminal
presentations. The None coefficient keeps the already sampled G₀,
while each Some coefficient uses the same original native padded row.
This is a pointwise read identity, not a comparison of different
conditional law versions. -/
theorem actual {m d : ℕ} (r : C m) (z : Z m d) :
    (lift (J:=Fin d) r).adjoint
      (ColdStartV13.VisitTerminalBPPaddedMomentum.pack m d (toLp 2 (z.1.2,z.2))) =
      slot r z := by
  apply ext_inner_left ℝ
  intro v
  let A := lift (J:=Fin d) r
  let y := ColdStartV13.VisitTerminalBPPaddedMomentum.pack m d (toLp 2 (z.1.2,z.2))
  change inner ℝ v (A.adjoint y)=inner ℝ v (slot r z)
  rw [A.adjoint_inner_right v y,←erase z (0:Space d) r]
  dsimp only [A,y]
  have hBank :
      bank m d (z,0) r=∑ i : Option (Fin (m+1)), inner ℝ (ColdStartV13.VisitTerminalPaddedFrame.ax i) r • col i (z,0) := by
    simp only [bank,sum_apply,ContinuousLinearMap.comp_apply]
    rfl
  rw [hBank,inner_sum,PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [real_inner_smul_right,axread]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change inner ℝ (r i*v j)
    (ColdStartV13.VisitTerminalBPPaddedMomentum.pack m d (toLp 2 (z.1.2,z.2)) (i,j)) =
    r i*inner ℝ (v j) (col i (z,0) j)
  rw [ColdStartV13.VisitTerminalBPPaddedMomentum.input]
  cases i with
  | none =>
    change inner ℝ (r none*v j) (z.2 j)=r none*inner ℝ (v j) (z.2 j)
    exact real_inner_smul_left _ _ _
  | some a =>
    change inner ℝ (r (some a)*v j) (z.1.2 (a,j))=
      r (some a)*inner ℝ (v j) (z.1.2 (a,j))
    exact real_inner_smul_left _ _ _

end
end ColdStartV13.VisitTerminalBetaPaddedFreshRows
#print axioms ColdStartV13.VisitTerminalBetaPaddedFreshRows.actual
