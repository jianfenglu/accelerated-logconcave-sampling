import ColdStartV13.VisitStackPureLocalRowPrice

/-! The local native stack's Gram on a raw physical W/G pair
is exactly the cube comparison Hessian bank. The block output
time and the auxiliary new rows cannot change this old cube. -/
namespace ColdStartV13.VisitMeanForceLocalGramAtPair
open MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitLocalAugmentedReadoutJets
open ColdStartV13.VisitScoreBlockCoordinates ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitStackLocalBankMatch ColdStartV13.VisitStackPureLocalRowPrice
open ColdStartV13.ForceMixing ColdStartV13.VisitController
noncomputable section
variable {d p : ℕ} {q L r : ℝ}
local notation "X" => V (Fin d)

theorem cube_read (F : Frame p q L X) (hr : 0 < r) (hr1 : r ≤ 1)
    (w : Bool → Cube p → ℝ) (x W G : X) (j : Cube p) :
    physicalReadRows F hr hr1 0 w (physicalPack r (x,r • (W,G))) (.inl j) =
      F.localSolve r hr hr1 x W G j := by
  let T : X × (X × X) := (x,r • (W,G))
  have hx : r • projectBlock none (physicalPack r T) = x := by
    change r • projectBlock none (threeBlock (r⁻¹ • T)) = x
    rw [threeBlock_none]
    exact smul_inv_smul₀ hr.ne' _
  have hW : projectBlock (some false) (physicalPack r T) = W := by
    change projectBlock (some false) (threeBlock (r⁻¹ • T)) = W
    rw [threeBlock_W]
    change r⁻¹ • (r • W) = W
    exact inv_smul_smul₀ hr.ne' _
  have hG : projectBlock (some true) (physicalPack r T) = G := by
    change projectBlock (some true) (threeBlock (r⁻¹ • T)) = G
    rw [threeBlock_G]
    change r⁻¹ • (r • G) = G
    exact inv_smul_smul₀ hr.ne' _
  simp only [show (x,r • (W,G)) = T from rfl,physicalReadRows, hx,hW,hG,zero_add]

theorem actual (F : Frame p q L X) (hr : 0 < r) (hr1 : r ≤ 1)
    (μ : Measure X) (u : ColdStartV13.VisitFreshLocalRows.Times) (x W G z : X) :
    localGram F hr hr1 μ u (x,r • (W,G)) z z =
      ∑ j : Cube p, smoothHessian μ (r*scale p (q^2) L j) (F.localSolve r hr hr1 x W G j) z z := by
  rw [localGram_read]
  apply Finset.sum_congr rfl
  intro j _
  rw [cube_read]
  rfl

end
end ColdStartV13.VisitMeanForceLocalGramAtPair
#print axioms ColdStartV13.VisitMeanForceLocalGramAtPair.cube_read
#print axioms ColdStartV13.VisitMeanForceLocalGramAtPair.actual
