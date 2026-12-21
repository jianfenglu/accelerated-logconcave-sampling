import ColdStartV13.VisitStackAmbientRadiusSelect
import ColdStartV13.VisitStackMixedScale

namespace ColdStartV13.VisitStackWholeTreeScaledRestrict
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaledObservedRead
open ColdStartV13.VisitNativeChronologicalBridge ColdStartV13.VisitPhysicalDiagonalMark
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "A" => Array X n
local notation "S" => State d m

theorem selected_read (r : Slots m n) (a : Y) (i : Idx n) :
    VisitStackArrayRows.read i (selectArray r a)=readBlock (label r i) a := by
  change VisitStackArrayRows.read i ((splitCLM n (r.pack (0,a))).2)=_
  rw [split_second,read_pack]
  rfl

/-- A single global full-tree scale may differ from this path outside
its geometric labels. Exact commutation does not read those ports. -/
theorem scale_pull (r : Slots m n) (R : Radii n) (s : Fin m→ℝ) (hs : ∀k,s k≠0)
    (hMatch : ∀i,s (label r i)=relativeRadius R i) (x : X) (a : Y) :
    selectPair r (x,scale s hs a)=scalePair R (selectPair r (x,a)) := by
  rw [select_pair,select_pair]
  change (x,selectArray r (scale s hs a))=(x,forward R (selectArray r a))
  refine Prod.ext rfl ?_
  apply VisitStackFlatRows.rows_ext
  intro i
  rw [selected_read,read_forward,selected_read,scaled_read,hMatch]

theorem inverse_pull (r : Slots m n) (R : Radii n) (s : Fin m→ℝ) (hs : ∀k,s k≠0)
    (hMatch : ∀i,s (label r i)=relativeRadius R i) (x : X) (a : Y) :
    selectPair r (x,(scale s hs).symm a)=(scalePair R).symm (selectPair r (x,a)) := by
  apply (scalePair R).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,←scale_pull r R s hs hMatch,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Derivative of a selected raw path has operator norm at most one
as a map from the genuine full weighted curve; no r⁻¹ factor. -/
theorem select_norm (r : Slots m n) : ‖selectPair (d:=d) r‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul,select_pair,Prod.norm_def,Prod.norm_def]
  change max ‖y.1‖ ‖selectArray r y.2‖≤max ‖y.1‖ ‖y.2‖
  refine max_le (le_max_left ‖y.1‖ ‖y.2‖) (le_trans ?_ (le_max_right ‖y.1‖ ‖y.2‖))
  apply max_le_all_rows
  intro i
  rw [selected_read]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [full_energy]
  exact Finset.single_le_sum (f:=fun k : Fin m=>‖readBlock k y.2‖^2)
    (fun k _=>sq_nonneg ‖readBlock k y.2‖) (Finset.mem_univ (label r i))

end
end ColdStartV13.VisitStackWholeTreeScaledRestrict
#print axioms ColdStartV13.VisitStackWholeTreeScaledRestrict.scale_pull
#print axioms ColdStartV13.VisitStackWholeTreeScaledRestrict.inverse_pull
#print axioms ColdStartV13.VisitStackWholeTreeScaledRestrict.select_norm
