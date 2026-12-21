import ColdStartV13.VisitStackAuxiliaryCoefficientKeepCenter
import ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress
import ColdStartV13.VisitStackPureLocalRowPrice
import ColdStartV13.VisitCoefficientNativeChartData

namespace ColdStartV13.VisitStackOriginalCurvatureBank
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitGrid
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot cube_row)
open ColdStartV13.VisitCoefficientConcreteMatrices (cube)
open ColdStartV13.VisitCoefficientSourceAddresses (grid)
open ColdStartV13.VisitCoefficientQuietDirections (chart)
open ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch wide_ports)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitStackPureLocalRowPrice ColdStartV13.VisitStackLocalBankMatch
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.ImplicitRowBlockLift
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "J" => V (Option Bool×Fin d)
local notation "P" => X×(X×X)

/-- Restrict the literal native Gram to its three physical readouts.
In particular the radius cancels in W and G, but not in the center. -/
theorem local_gram (D : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (u : Times) (x W G z : X) (s : J)
    (h0 : r • projectBlock none s=x)
    (hW : projectBlock (some false) s=W) (hG : projectBlock (some true) s=G) :
    localGram D.frame hr hr₁ (gibbs (scaledPotential D.U D.a)) u
      (x,r • (W,G)) z z=cube D hr hr₁ s z := by
  let p : P := (x,r • (W,G))
  have hN : (physicalPack (d:=d) r) p = threeBlock (r⁻¹ • p) := rfl
  have hx : r • projectBlock none (physicalPack r p)=x := by
    rw [hN,threeBlock_none]
    change r • (r⁻¹ • x)=x
    exact smul_inv_smul₀ hr.ne' _
  have hw : projectBlock (some false) (physicalPack r p)=W := by
    rw [hN,threeBlock_W]
    change r⁻¹ • (r • W)=W
    exact inv_smul_smul₀ hr.ne' _
  have hg : projectBlock (some true) (physicalPack r p)=G := by
    rw [hN,threeBlock_G]
    change r⁻¹ • (r • G)=G
    exact inv_smul_smul₀ hr.ne' _
  change localGram D.frame hr hr₁ (gibbs (scaledPotential D.U D.a)) u p z z=_
  rw [localGram_read]
  unfold cube
  apply Finset.sum_congr rfl
  intro k _
  simp only [physicalClockRadius,physicalReadRows,zero_add,hx,hw,hg,h0,hW,hG]

/-- The actual compact chart and the full coefficient bank read the
same local comparison cube on the same physical input, not just
the same Gaussian marginals. -/
theorem local_read (D : Data d) (H : D.H=h+1) (w : N D.p h)
    (u : Times) (t : ℝ) (u₀ : D.ClockChoice) (g₁ g₂ : ℝ)
    (x z : X) (y : ArraySpace (Total D.p D.H+1) d) :
    let i := root D w
    let a := branch D H w
    let l := List.ofFn a.2
    let r := radius D.q i.val l
    let hr := radius_bounds D.frame.q_pos D.frame.q_ceil i.val l
    let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun j=>Total D.p j+1) H) ▸ y
    let raw := draw g₁ g₂ (pack D.p h d (x,keep (select (p:=D.p) (h:=h)) y'))
    localGram D.frame hr.1 hr.2 (gibbs (scaledPotential D.U D.a)) u
      (centerRay D.frame g₁ g₂ w.val raw,r • (actualW w.val raw,actualG g₁ g₂ w.val raw)) z z =
      ∑ k,VisitCoefficientRetainedRows.row D t u₀ x (grid D i a k) y z := by
  intro i a l r hr y' raw
  let j := nodeSlot D i a
  let T := chart D.frame r x i.val l j y
  let port := VisitStackAuxiliaryCoefficientCenter.port w
  have hPhys :
      (centerRay D.frame g₁ g₂ w.val raw,actualW w.val raw,actualG g₁ g₂ w.val raw) =
        (VisitCoefficientFreshPhysicalCenter.center D.frame x i.val l y',
          readBlock (noise port).castSucc y',readBlock (active port).castSucc y') :=
    VisitStackAuxiliaryCoefficientKeepCenter.actual D.frame g₁ g₂ x y' w
  have hPorts : (readBlock (noise j).castSucc y,readBlock (active j).castSucc y) =
      (readBlock (noise port).castSucc y',readBlock (active port).castSucc y') :=
    wide_ports D H w y
  have hCentCast (H₀ : ℕ) (hH₀ : H₀=h+1) (Y : ArraySpace (Total D.p H₀+1) d) :
      VisitCoefficientFreshPhysicalCenter.center D.frame x i.val l Y =
        VisitCoefficientFreshPhysicalCenter.center D.frame x i.val l
          ((congrArg (fun j=>Total D.p j+1) hH₀) ▸ Y) := by
    subst H₀
    rfl
  have hCenter : centerRay D.frame g₁ g₂ w.val raw=VisitCoefficientFreshPhysicalCenter.center D.frame x i.val l y :=
    (congrArg (fun pp : P=>pp.1) hPhys).trans (hCentCast D.H H y).symm
  have hW : actualW w.val raw=readBlock (noise j).castSucc y :=
    (congrArg (fun pp : P=>pp.2.1) hPhys).trans (congrArg Prod.fst hPorts).symm
  have hG : actualG g₁ g₂ w.val raw=readBlock (active j).castSucc y :=
    (congrArg (fun pp : P=>pp.2.2) hPhys).trans (congrArg Prod.snd hPorts).symm
  have hs := VisitCoefficientNativeChartData.state D.frame r x i.val l j y
  have hN : r • projectBlock none T=centerRay D.frame g₁ g₂ w.val raw := by
    change r • projectBlock none (chart D.frame r x i.val l j y)=_
    rw [hs.1,smul_inv_smul₀ hr.1.ne',hCenter]
  have hw : projectBlock (some false) T=actualW w.val raw := hs.2.1.trans hW.symm
  have hg : projectBlock (some true) T=actualG g₁ g₂ w.val raw := hs.2.2.trans hG.symm
  exact (local_gram D hr.1 hr.2 u _ _ _ z T hN hw hg).trans
    (cube_row D t u₀ i a x y z)

end
end ColdStartV13.VisitStackOriginalCurvatureBank
#print axioms ColdStartV13.VisitStackOriginalCurvatureBank.local_gram
#print axioms ColdStartV13.VisitStackOriginalCurvatureBank.local_read
