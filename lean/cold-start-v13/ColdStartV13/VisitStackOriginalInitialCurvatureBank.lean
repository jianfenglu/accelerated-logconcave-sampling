import ColdStartV13.VisitStackAuxiliaryCoefficientKeepCenter
import ColdStartV13.VisitStackPureInitialRowPrice
import ColdStartV13.VisitCoefficientSliceBudget

namespace ColdStartV13.VisitStackOriginalInitialCurvatureBank
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledTableAddresses (Root)
open ColdStartV13.VisitStackPureInitialRowPrice ColdStartV13.VisitInitialFejerSupport
open ColdStartV13.VisitCoefficientRetainedRows (root_row)
open ColdStartV13.VisitCoefficientSourceAddresses (root)
open ColdStartV13.VisitTerminalAllNodeTape (B source)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select read_keep_root)
open ColdStartV13.VisitSubarrayCoordinates (keep)
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- The initial discrete Gram reads exactly the retained coefficient
root table, on the same raw input as in the local row price. -/
theorem actual (D : Data d) (H : D.H=h+1)
    (t : ℝ) (u : D.ClockChoice) (g₁ g₂ : ℝ) (x z : X)
    (y : ArraySpace (Total D.p D.H+1) d) :
    let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun j=>Total D.p j+1) H) ▸ y
    let raw := draw g₁ g₂ (pack D.p h d (x,keep (select (p:=D.p) (h:=h)) y'))
    initialGram D.frame (gibbs (scaledPotential D.U D.a)) (raw.1.1,comparisonZ g₁ g₂ raw) z z =
      ∑ i : Root D.p,VisitCoefficientRetainedRows.row D t u x (root D i) y z := by
  intro y' raw
  let b : B D.p h d := pack D.p h d (x,keep (select (p:=D.p) (h:=h)) y')
  have hh : source g₁ g₂ raw=b := realized g₁ g₂ b
  have hx : raw.1.1=x := rfl
  have hz₀ : comparisonZ g₁ g₂ raw=readBlock 0 y' :=
    (congrArg (fun v : B D.p h d=>v.1.2) hh).trans
      (read_keep_root (p:=D.p) (h:=h) y')
  have hz₁ : (reads D.p D.H d).Z (VisitCoefficientSplitArray.keep y)=readBlock 0 y' := by
    have cast_root (H₀ : ℕ) (hH₀ : H₀=h+1) (Y : ArraySpace (Total D.p H₀+1) d) :
        (reads D.p H₀ d).Z (VisitCoefficientSplitArray.keep Y)=
          readBlock 0 ((congrArg (fun j=>Total D.p j+1) hH₀) ▸ Y) := by
      subst H₀
      exact VisitStackAuxiliaryCoefficientCenter.root_port Y
    exact cast_root D.H H y
  rw [initialGram_read,hx,hz₀,←hz₁]
  simp only [root_row]
  apply Finset.sum_subtype (activeRoots D.p)
  intro n
  simp [activeRoots]

end
end ColdStartV13.VisitStackOriginalInitialCurvatureBank
#print axioms ColdStartV13.VisitStackOriginalInitialCurvatureBank.actual
