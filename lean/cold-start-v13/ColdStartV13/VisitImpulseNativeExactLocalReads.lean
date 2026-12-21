import ColdStartV13.VisitImpulseNativeExactLocal

namespace ColdStartV13.VisitImpulseNativeExactLocalReads
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitImpulseNativeExactLocal
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d (M p h)

theorem pack_formula (F : Frame p q L X) (g₁ g₂ : ℝ) (z : E) :
    pack p h d (formula F g₁ g₂ z)=core F g₁ g₂ (pack p h d z) := by
  let w := core F g₁ g₂ (pack p h d z)-pack p h d z
  have hInv := DFunLike.congr_fun (right_inv p h d) w
  change pack p h d (fill p h d w)=w at hInv
  change pack p h d (z+fill p h d w)=_
  rw [map_add,hInv]
  dsimp only [w]
  abel

theorem root (F : Frame p q L X) (g₁ g₂ : ℝ) (z : E) :
    let J := lift (d:=d) (basis (slot (p:=p) (h:=h) none))
    (formula F g₁ g₂ z).1=z.1 ∧ J.adjoint (formula F g₁ g₂ z).2=J.adjoint z.2 := by
  intro J
  have hz := congrArg Prod.fst (pack_formula F g₁ g₂ z)
  have hRead (y : E) : J.adjoint y.2=peek (slot (p:=p) (h:=h) none) y := by
    change (lift (d:=d) (basis (slot (p:=p) (h:=h) none))).adjoint y.2=readBlock _ y.2
    ext j
    rw [basis_adjoint,readBlock_apply]
  refine ⟨congrArg (fun z : X×X=>z.1) hz,?_⟩
  rw [hRead,hRead]
  exact congrArg (fun z : X×X=>z.2) hz

end
end ColdStartV13.VisitImpulseNativeExactLocalReads
#print axioms ColdStartV13.VisitImpulseNativeExactLocalReads.root
