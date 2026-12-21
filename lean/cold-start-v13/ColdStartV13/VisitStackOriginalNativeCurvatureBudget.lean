import ColdStartV13.VisitStackOriginalCurvatureBank
import ColdStartV13.VisitStackOriginalInitialCurvatureBank
import ColdStartV13.VisitCoefficientTableSelection
import ColdStartV13.VisitStackNativeCurvatureAddress

namespace ColdStartV13.VisitStackOriginalNativeCurvatureBudget
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitAncestralStack
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.GibbsCurvature
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.VisitStackPureLocalRowPrice (localGram)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientTableSelection (root_le grid_le)
open ColdStartV13.VisitStackNativeCurvatureAddress (rawEnergy)
open ColdStartV13.VisitTerminalAllNodeTape (atNode)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- The true initial-plus-ancestor curvature is covered by the
literal discrete part of the weighted table at every retained array and every test vector.
The only multiplicity bound is the number of actual geometric legs. -/
theorem actual (D : Data d) (H : D.H=h+1) (i : Clock D.p) (hi : i∈rootIndices D.p)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) (1/2)) (choice : D.ClockChoice) (u : Times)
    (g₁ g₂ : ℝ) (x z : X) (y : ArraySpace (Total D.p D.H+1) d)
    (l : List (Clock D.p)) (hl : l.length≤h) :
    let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun j=>Total D.p j+1) H) ▸ y
    let jRaw := draw g₁ g₂ (pack D.p h d (x,keep (select (p:=D.p) (h:=h)) y'))
    let cost := weighted 0 (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x k y z))
    ENNReal.ofReal (rawEnergy D.frame (gibbs (scaledPotential D.U D.a)) i u g₁ g₂ jRaw z l) ≤
      ((l.length+1:ℕ):ℝ≥0∞)*cost := by
  intro y' jRaw cost
  let E := fun j : D.Idx=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x j y z)
  have hpos (j : D.Idx) : 0≤VisitCoefficientRetainedRows.row D t choice x j y z :=
    VisitCoefficientRetainedRows.nonneg D ht choice x j y z
  induction l with
  | nil =>
    change ENNReal.ofReal (initialGram D.frame (gibbs (scaledPotential D.U D.a))
      (jRaw.1.1,comparisonZ g₁ g₂ jRaw) z z) ≤ ((1:ℕ):ℝ≥0∞)*cost
    have he := VisitStackOriginalInitialCurvatureBank.actual (h:=h) D H t choice g₁ g₂ x z y
    change initialGram D.frame (gibbs (scaledPotential D.U D.a))
      (jRaw.1.1,comparisonZ g₁ g₂ jRaw) z z =
      ∑ k,VisitCoefficientRetainedRows.row D t choice x (VisitCoefficientSourceAddresses.root D k) y z at he
    rw [he,ENNReal.ofReal_sum_of_nonneg (fun k _=>hpos _),Nat.cast_one,one_mul]
    exact root_le D 0 E
  | cons j l ih =>
    have hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let w := atNode i hi l hl'
    let r := radius D.q i l
    let hr := radius_bounds D.frame.q_pos D.frame.q_ceil i l
    let a₀ : X×(X×X) := (rawCenter D.frame g₁ g₂ i l jRaw,r •
      (comparisonW (nodePath i l) jRaw,comparisonG g₁ g₂ (nodePath i l) jRaw))
    let K := localGram D.frame hr.1 hr.2 (gibbs (scaledPotential D.U D.a)) u a₀ z z
    have hLocal := VisitStackOriginalCurvatureBank.local_read D H w u t choice g₁ g₂ x z y
    have hC : centerRay D.frame g₁ g₂ w.val jRaw=rawCenter D.frame g₁ g₂ i l jRaw :=
      centerRay_eq_raw D.frame g₁ g₂ i l hl'.le jRaw
    have hpath : rayPath w.val=l := rayPath_rayAt i l hl'.le
    have hW : actualW w.val jRaw=comparisonW (nodePath i l) jRaw := by
      rw [actualW,hpath]; rfl
    have hG : actualG g₁ g₂ w.val jRaw=comparisonG g₁ g₂ (nodePath i l) jRaw := by
      rw [actualG,hpath]; rfl
    have hEq : K=∑ k,VisitCoefficientRetainedRows.row D t choice x
        (VisitCoefficientSourceAddresses.grid D (VisitStackAuxiliaryCoefficientNodeAddress.root D w)
          (VisitStackAuxiliaryCoefficientNodeAddress.branch D H w) k) y z := by
      have hL : List.ofFn (VisitStackAuxiliaryCoefficientNodeAddress.branch D H w).2=l := hpath
      have hRoot : (VisitStackAuxiliaryCoefficientNodeAddress.root D w).val=i := rfl
      change localGram D.frame _ _ (gibbs (scaledPotential D.U D.a)) u
        (centerRay D.frame g₁ g₂ w.val jRaw,
          radius D.q (VisitStackAuxiliaryCoefficientNodeAddress.root D w).val
            (List.ofFn (VisitStackAuxiliaryCoefficientNodeAddress.branch D H w).2) •
              (actualW w.val jRaw,actualG g₁ g₂ w.val jRaw)) z z = _ at hLocal
      simpa only [hL,hRoot,hC,hW,hG,K,a₀,r] using hLocal
    have hKe : ENNReal.ofReal K≤cost := by
      rw [hEq,ENNReal.ofReal_sum_of_nonneg (fun k _=>hpos _)]
      exact grid_le D 0 E _ _
    change ENNReal.ofReal (rawEnergy D.frame (gibbs (scaledPotential D.U D.a)) i u g₁ g₂ jRaw z l+K) ≤ _
    exact (ENNReal.ofReal_add_le.trans (add_le_add (ih hl'.le) hKe)).trans_eq (by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul])

end
end ColdStartV13.VisitStackOriginalNativeCurvatureBudget
#print axioms ColdStartV13.VisitStackOriginalNativeCurvatureBudget.actual
