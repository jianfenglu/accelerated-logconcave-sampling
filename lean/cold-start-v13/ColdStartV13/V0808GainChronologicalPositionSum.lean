import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalPositionMarks
import ColdStartV13.V0808GainChronologicalRootMark

/-! Split the true chronological position pairing into the physical
root and the local centre marks. The W/G marks are not silently
deleted; their tested displacements are literally zero. -/
namespace ColdStartV13.V0808GainChronologicalPositionSum
open InnerProductSpace
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitStackProgramRoutes (pack)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx takeRead)
open ColdStartV13.VisitStackScaledReadIdentity (scaleReads)
open ColdStartV13.VisitStackTapeLagRouting (read root_read append_read)
open ColdStartV13.V0808GainChronologicalRootMark (rootMark)
open ColdStartV13.V0808GainChronologicalPositionMarks (center_position)
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d

def localSum : {n : ℕ}→(ReadIdx n→X)→X
  | 0, _ => 0
  | n+1, m => localSum (n:=n) (fun i=>m (.inl i))+m (.inr none)

set_option maxHeartbeats 800000 in
theorem exact_split (R : Radii n) (P : Program X n) (m : ReadIdx n→X) (z : X) :
    (∑ i,⟪m i,takeRead i (scaleReads R (read P (pack z 0)))⟫_ℝ)=
      ⟪rootMark m false,z⟫_ℝ+⟪localSum m,z⟫_ℝ := by
  induction R with
  | root =>
    cases P with
    | root t f =>
      have hz : scaleReads Radii.root (read (.root t f) (pack z 0))=(z,(0:X)) := by
        change read (.root t f) (z,(0:X))=(z,0)
        exact root_read t f (z,0)
      rw [hz]
      change (∑ i : Bool,⟪m i,takeRead (n:=0) i (z,(0:X))⟫_ℝ)=_
      rw [Fintype.sum_bool]
      change ⟪m true,(0:X)⟫_ℝ+⟪m false,z⟫_ℝ=⟪m false,z⟫_ℝ+⟪(0:X),z⟫_ℝ
      simp only [inner_zero_right,inner_zero_left,zero_add,add_zero]
  | @append n R r hr ih =>
    cases P with
    | block P a b f =>
      have hz : scaleReads (R.append r hr) (read (.block P a b f) (pack z 0))=
          (scaleReads R (read P (pack z 0)),(z,(0:X×X))) := by
        rw [append_read]
        change (scaleReads R (read P (pack z 0)),(center P (pack z 0),r • (0:X×X)))=_
        rw [center_position,smul_zero]
      rw [hz]
      change (∑ i : ReadIdx n ⊕ Option Bool,⟪m i,
        takeRead (n:=n+1) i (scaleReads R (read P (pack z 0)),(z,(0:X×X)))⟫_ℝ)=_
      rw [Fintype.sum_sum_type]
      have hLocal :
          (∑ i : Option Bool,⟪m (.inr i),
            takeRead (n:=n+1) (.inr i) (scaleReads R (read P (pack z 0)),(z,(0:X×X)))⟫_ℝ)=
          ⟪m (.inr none),z⟫_ℝ := by
        rw [Fintype.sum_option,Fintype.sum_bool]
        change ⟪m (.inr none),z⟫_ℝ+
          (⟪m (.inr (some true)),(0:X)⟫_ℝ+⟪m (.inr (some false)),(0:X)⟫_ℝ)=_
        simp only [inner_zero_right,add_zero]
      rw [hLocal]
      change (∑ i : ReadIdx n,⟪m (.inl i),takeRead i (scaleReads R (read P (pack z 0)))⟫_ℝ)+
        ⟪m (.inr none),z⟫_ℝ=
        ⟪rootMark (fun i : ReadIdx n=>m (.inl i)) false,z⟫_ℝ+
          ⟪localSum (fun i : ReadIdx n=>m (.inl i))+m (.inr none),z⟫_ℝ
      rw [ih P (fun i=>m (.inl i)),inner_add_left,add_assoc]

end
end ColdStartV13.V0808GainChronologicalPositionSum
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPositionSum.exact_split
#print axioms ColdStartV13.V0808GainChronologicalPositionSum.exact_split
