import ColdStartV13.VisitCoefficientSkewNativeRead
import ColdStartV13.VisitCoefficientPairPiola
namespace ColdStartV13.VisitCoefficientSkewColumns
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitCoefficientZeroAdjoint ColdStartV13.VisitCoefficientSkewCoordinates
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficientOrbitMatrix
open ColdStartV13.ClockActualJointSkew ColdStartV13.ClockFittedAllSlots
open ColdStartV13.VisitCoefficientActualAngular ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPairPiola ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitGrid ColdStartV13.VisitArrayConditioning
open private ColdStartV13.ClockActualJointSkew.partial_entry ColdStartV13.ClockActualJointSkew.matrix_entry_adjoint from ColdStartV13.ClockActualJointSkew
open private ColdStartV13.ClockFittedAllSlots.basisDir_sum_local from ColdStartV13.ClockFittedAllSlots
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => V ι
local notation "Z" => V (Bool×ι)
local notation "W" => V (Option Bool×ι)

omit [DecidableEq ι] in
theorem two_at (z : Z) (b : Bool) (i : ι) : twoBlocks z (some b,i)=z (b,i) := by
  cases b <;> simp [twoBlocks,projectBlock,includeBlock_apply]
omit [DecidableEq ι] in
theorem two_out (z : Z) (i : ι) : twoBlocks z (none,i)=0 := by
  simp [twoBlocks,includeBlock_apply]
theorem two_adj (w : W) (j : Bool×ι) : twoBlocks.adjoint w j=w (twoCoordinates j) := by
  have hi (v : Z) : inner ℝ (basisDir j) v=v j := by simp [basisDir,EuclideanSpace.inner_single_left]
  rw [←hi,(twoBlocks (ι:=ι)).adjoint_inner_right (basisDir j) w,twoBlocks_basis]
  simp [basisDir,EuclideanSpace.inner_single_left]
theorem local_project {p H d : ℕ} (j : Fin (size p H)) :
    (localP (d:=d) j).comp (localP j).adjoint=twoBlocks.comp twoBlocks.adjoint := by
  rw [VisitCoefficientPairPiola.projection]
  ext v ⟨b,i⟩
  rcases b with _|b
  · change (I d (R d v)) (none,i)=_
    simp [I,includeBlock_apply,two_out]
  · cases b <;> simp [I,R,two_at,two_adj,twoCoordinates,projectBlock,includeBlock_apply] <;> rfl

omit [DecidableEq ι] in
theorem source (x : X) (z : Z) :
    projectBlock (some false) (includeBlock none x+twoBlocks z)=projectBlock false z := by
  ext i
  simp [projectBlock,includeBlock_apply,two_at]
omit [DecidableEq ι] in
theorem base (x : X) (z : Z) :
    projectBlock none (includeBlock none x+twoBlocks z)=x := by
  ext i
  simp [projectBlock,includeBlock_apply,two_out]

theorem columns (M : X→X→L[ℝ]X) (x : X) (δ : ℝ) (i : Bool×ι) (z : Z) :
    let K := skew (fun w=>δ • M w)
    δ • (jointSkew M (includeBlock none x+twoBlocks z)) (twoBlocks (basisDir i))=
       ∑ j,K j i z • twoBlocks (basisDir j) := by
  intro K
  let col : Z := WithLp.toLp 2 (fun j=>K j i z)
  have hcol : (∑ j,K j i z • twoBlocks (basisDir j))=twoBlocks col := by
    simp_rw [←map_smul]
    rw [←map_sum]
    exact congrArg twoBlocks (ColdStartV13.ClockFittedAllSlots.basisDir_sum_local col)
  rw [hcol,twoBlocks_basis]
  let y := includeBlock none x+twoBlocks z
  let P := M (projectBlock (some false) y)
  rcases i with ⟨b,i⟩
  apply PiLp.ext
  rintro ⟨c,j⟩
  change δ*(entry (blockCLM (some false) (some true) P) (c,j) (some b,i)-
    entry (blockCLM (some true) (some false) (realAdj P)) (c,j) (some b,i))=_
  rw [ColdStartV13.ClockActualJointSkew.partial_entry,ColdStartV13.ClockActualJointSkew.partial_entry,
    ColdStartV13.ClockActualJointSkew.matrix_entry_adjoint]
  cases c with
  | none => simp [two_out]
  | some c =>
    cases c <;> cases b <;> simp [two_at,col,K,skew,P,y,source,entry,PiLp.smul_apply]
end
end ColdStartV13.VisitCoefficientSkewColumns
#print axioms ColdStartV13.VisitCoefficientSkewColumns.local_project
#print axioms ColdStartV13.VisitCoefficientSkewColumns.columns


