import ColdStartV13.VisitGaussianV0704Step21OriginalAncestry
import ColdStartV13.VisitGaussianV0704Step19CreatorDiscrepancy
import ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex

open private ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path
  from ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex
namespace ColdStartV13.VisitGaussianV0704Step53NativeCreatorEdge
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianCreatorDeltaRMS
open ColdStartV13.VisitGaussianNativeCreatorStamp (Birth)
open ColdStartV13.VisitGaussianV0704Step16PairedTree ColdStartV13.VisitGaussianV0704Step17FixedTrace
open ColdStartV13.VisitGaussianV0704Step19CreatorDiscrepancy ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step21OriginalAncestry
open ColdStartV13.VisitArrayConditioning WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

abbrev Δ {C : Data d} (v : Entry C) : E := delta v.2.2.exec v.2.2.cmp.cfg

/-- At a row with no creator visit (the initial table or a lookup into
it), the original two formal centers really agree. -/
theorem no_birth (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (v : Entry C) (hv : v∈forest C B g n X Z)
    (hd : v.2.2.stamp.current=none) : Δ v=0 := by
  obtain ⟨past,hP,_⟩:=forest_ledger C B g n X Z v hv
  have h := recalled C B g n v.2.2 past hP
  simpa only [hd] using h

/-- At a true creator edge the formal discrepancy obeys the
pointwise original recurrence with the creator's own active
reference errors. No fixed choice of the stored grid j is needed
for RMS: every literal frac satisfies 0≤frac≤1. -/
theorem actual (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (v u : Entry C)
    (hv : v∈forest C B g n X Z) (hu : u∈forest C B g n X Z) {birth : Birth C.p}
    (hd : v.2.2.stamp.current=some birth) (hp : u.2.2.cmp.cfg.path=birth.address) :
    ‖Δ v‖≤‖Δ u‖+∑ i : Fin (activeRefs u.2.2.exec.row).length,
      let a:=(activeRefs u.2.2.exec.row).get i
      |a.2| * ‖implReturn C g n (u.1 - 1) u.2.2.exec a.1-compReturn C B n (u.1 - 1) u.2.2.cmp a.1‖ := by
  obtain ⟨past,hP,hF⟩:=forest_ledger C B g n X Z v hv
  have h := recalled C B g n v.2.2 past hP
  rw [hd] at h
  obtain ⟨p,hp',hPath,j,hvGrid⟩:=h
  have hPath' : (label p).path=(label u).path := by
    change p.2.2.exec.path=u.2.2.exec.path
    have hpL : p.2.2.exec.path=p.2.2.cmp.cfg.path := congrArg Layout.path p.2.2.hLayout
    have huL : u.2.2.exec.path=u.2.2.cmp.cfg.path := congrArg Layout.path u.2.2.hLayout
    rw [hpL,huL,hPath,hp]
  have he : p=u := ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path
    C B g n X Z (hF p hp') hu hPath'
  subst p
  let R := radiusRatio C u.2.2.cmp
  let frac := tAt C.p R j/VisitShift.endpoint R
  let f := fun i : Fin (activeRefs u.2.2.exec.row).length=>
    let a:=(activeRefs u.2.2.exec.row).get i
    a.2 • (implReturn C g n (u.1 - 1) u.2.2.exec a.1-compReturn C B n (u.1 - 1) u.2.2.cmp a.1)
  have hV := valid C u.2.2.hCmp
  have hr : 0<R := ratio_pos C hV
  have hr₁ : R≤1/2 := hV.ratio_hi
  have hE : 0<VisitShift.endpoint R := Real.sqrt_pos.2 (by
    nlinarith [pow_le_pow_left₀ hr.le hr₁ 2])
  have ht := time_bounds C.p R
    (QuadratureError.node_mem_unitInterval (2^C.p) j.2.1).1
    (QuadratureError.node_mem_unitInterval (2^C.p) j.2.1).2
  have hFrac0 : 0≤frac := div_nonneg ht.1 hE.le
  have hFrac : frac≤1 := (div_le_one hE).mpr ht.2
  have hEq : Δ v=Δ u+frac • ∑ i,f i := hvGrid.trans (creation C B g n u j)
  rw [hEq]
  calc
    _ ≤ ‖Δ u‖+‖frac • ∑ i,f i‖ := norm_add_le _ _
    _ ≤ ‖Δ u‖+‖∑ i,f i‖ := by
      rw [norm_smul,Real.norm_of_nonneg hFrac0]
      exact add_le_add (le_refl _) (mul_le_of_le_one_left (norm_nonneg _) hFrac)
    _ ≤ _ := by
      refine add_le_add (le_refl _) ?_
      have h := norm_sum_le (s:=Finset.univ) (f:=f)
      simpa only [f,norm_smul,Real.norm_eq_abs] using h

end
end ColdStartV13.VisitGaussianV0704Step53NativeCreatorEdge
#print axioms ColdStartV13.VisitGaussianV0704Step53NativeCreatorEdge.actual
