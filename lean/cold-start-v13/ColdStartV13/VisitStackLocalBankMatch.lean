import ColdStartV13.VisitStackLocalWeighted
import ColdStartV13.VisitFreshPhysicalTriple

namespace ColdStartV13.VisitStackLocalBankMatch
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitFreshPhysicalTriple ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitFreshLocalRows
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitGrid
open ColdStartV13.ImplicitRowBlockLift
noncomputable section
variable {d p : ℕ} {q L r : ℝ}
local notation "E" => V (Fin d)
local notation "S" => Triple (Fin d)
local notation "J" => Joint (Fin d)

/-- The well-scaled nested product uses one common r-normalizer.
The center returns to physical units inside the original joint row;
the raw W/G inputs use the original scaled-tape inverse directly. -/
def physicalPack (r : ℝ) : S→L[ℝ]J :=
  (threeBlock (ι:=Fin d)).comp (r⁻¹ • ContinuousLinearMap.id ℝ S)

theorem physicalPack_norm (hr : 0<r) : ‖physicalPack (d:=d) r‖≤3*r⁻¹ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul threeBlock_norm ?_ (norm_nonneg _) (by norm_num)
  exact (ContinuousLinearMap.opNorm_smul_le _ _).trans (by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le)

def onePair (b : Bool) : E×E→L[ℝ]E :=
  if b then ContinuousLinearMap.snd ℝ E E else ContinuousLinearMap.fst ℝ E E

theorem onePair_norm (b : Bool) : ‖onePair (d:=d) b‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  cases b with
  | false => simpa [onePair] using norm_fst_le w
  | true => simpa [onePair] using norm_snd_le w

/-- Exact pointwise equality between each original local chart
primitive correction and the true weighted physical W/G read. Thus
the checked first/second weighted row bank applies to this precise
component, not merely to a look-alike function at another center. -/
theorem physical_local_read (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (u : Times) (b : Bool) (z : S) :
    onePair b (correction F hr hr1 u z.1 (r⁻¹ • z.2)) =
      physicalReadRows F hr hr1 0 (pairWeights p r q L u) (physicalPack r z) (.inr b) := by
  have hx : r • projectBlock none (physicalPack r z)=z.1 := by
    change r • projectBlock none (threeBlock (r⁻¹ • z))=z.1
    rw [threeBlock_none]
    change r • (r⁻¹ • z.1)=z.1
    exact smul_inv_smul₀ hr.ne' _
  have hw : projectBlock (some false) (physicalPack r z)=(r⁻¹ • z.2).1 := by
    change projectBlock (some false) (threeBlock (r⁻¹ • z))=_
    rw [threeBlock_W]
    rfl
  have hg : projectBlock (some true) (physicalPack r z)=(r⁻¹ • z.2).2 := by
    change projectBlock (some true) (threeBlock (r⁻¹ • z))=_
    rw [threeBlock_G]
    rfl
  simp only [physicalReadRows,hx,hw,hg,zero_add,correction]
  cases b <;> rfl

#print axioms physical_local_read
end
end ColdStartV13.VisitStackLocalBankMatch
