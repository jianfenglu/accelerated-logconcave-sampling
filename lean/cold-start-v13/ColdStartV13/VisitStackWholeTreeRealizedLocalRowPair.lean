import ColdStartV13.VisitStackWholeTreeLocalFirstInput
import ColdStartV13.VisitStackWholeTreeSameRow
import ColdStartV13.VisitStackNativeDetBook
import ColdStartV13.VisitStackWholeTreeMixedPrice

namespace ColdStartV13.VisitStackWholeTreeRealizedLocalRowPair
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeTraceReinsertion ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalFullArrayPack (native)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitStackAuxiliaryFullChronology (atNode fullSlots rows_nodup)
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackWholeTreePhysicalInverse (Row)
open ColdStartV13.VisitStackWholeTreePhysicalRadius (physicalRadius)
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
open scoped NNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- Realize the two actual physical ports, directly from the original
signed native readout. No probability measure or Book is reselected:
this is the deterministic first bound on the given whole chart. -/
theorem actual {A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x)
    (i k : Clock (s*A)) (hi : i∈rootIndices (s*A)) (l : List (Clock (s*A)))
    (hl : l.length+1≤h) (hLen : l.length+1≤K)
    (g₁ g₂ t : ℝ) (u : UBox)
    (E₀ : ColdStartV13.VisitTerminalAllNodeTape.B (s*A) h d≃
      ColdStartV13.VisitTerminalAllNodeTape.B (s*A) h d)
    (C : State d (M (s*A) h)≃State d (M (s*A) h))
    (hC : C=native (E₀.trans (shearPack t))) :
    let q := Precision.q A K
    let a := Precision.a A K
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let S := State d (M (s*A) h)
    let w := atNode i hi l (by omega)
    let B : NNReal := ⟨264241152*q⁻¹^11*a,by
      have hq : 0<Precision.q A K := Precision.q_pos (by omega)
      have ha : 0<Precision.a A K := Precision.a_pos (by omega)
      positivity⟩
    (∀y : S,(peek (slot (some (.inl w))) (C y),peek (slot (some (.inr w))) (C y))=
      actualLocalReadout F g₁ g₂ w.val u
        (draw g₁ g₂ (VisitTerminalFullArrayPack.pack (s*A) h d y))) →
    ∃ (R : Radii (l.length+1)) (P : Program X (l.length+1))
      (e : Tape X (l.length+1)≃Tape X (l.length+1)),
      TaggedEndpoint (depth:=h) F i l R P ∧ Realized F hp R P ∧
      KnownFibres P ∧ smooth 3 P ∧ VisitStackArrayScale.unitRadii R ∧ weightsOk (scaled R P) ∧
      smallBlocks (VisitStackScheduleNativeProbe.rowPrice A K hK) (scaled R P) ∧
      mixedBlocks (VisitStackScheduleNativeProbe.rowPrice A K hK) R P ∧
      (∀y,e y=VisitStackScaledPath.chart P y) ∧
      Nonempty (Row (native E₀) (physicalRadius q) (slot (some (.inl w))) B) ∧
      Nonempty (Row (native E₀) (physicalRadius q) (slot (some (.inr w))) B) := by
  intro q a F hp S w B hRows
  obtain ⟨R,P,hReal,hFib,hSmooth,hUnit,hW,hSmall,hMix,hTag,hTrace⟩ :=
    VisitStackOriginalTaggedEndpoint.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode h i l
      (Nat.le_of_succ_le hl) u
  obtain ⟨e,_,hT,_,_,_,_⟩ := VisitStackNativeDetBook.product P hFib
  have hRead (z : Input (s*A) (h+1) d) :
      (e (rawTrace g₁ g₂ i z (k::l))).2=
        actualLocalReadout F g₁ g₂ (rayAt i l (Nat.le_of_succ_le hl)) u z := by
    let w₀ := rayAt i l (Nat.le_of_succ_le hl)
    have hRaw : rawTrace g₁ g₂ i z (k::l)=
        (rawTrace g₁ g₂ i z l,actualW w₀ z,actualG g₁ g₂ w₀ z) := by
      have hpath : rayPath w₀=l := rayPath_rayAt _ _ _
      change (rawTrace g₁ g₂ i z l,comparisonW (nodePath i l) z,
        comparisonG g₁ g₂ (nodePath i l) z)=
          (rawTrace g₁ g₂ i z l,actualW w₀ z,actualG g₁ g₂ w₀ z)
      rw [actualW,actualG,hpath]; rfl
    calc
      _=(VisitStackScaledPath.chart P (rawTrace g₁ g₂ i z (k::l))).2 :=
        congrArg (fun y : Tape X (l.length+1)=>y.2) (hT _)
      _=actualLocalReadout F g₁ g₂ w₀ u z := by
        rw [hRaw]
        exact congrArg (fun y : Tape X (l.length+1)=>y.2) (hTrace g₁ g₂ z)
  obtain ⟨hLeft,hRight⟩ := VisitStackWholeTreeSameRow.actual F i k hi l hl g₁ g₂ t u E₀ C hC e hRead hRows
  have hMixed : LipschitzWith B (mixedDisp R P) :=
    VisitStackWholeTreeMixedPrice.actual hA hK hdy hCut hLen R P hW hSmall hMix
  have rLeft : Nonempty (Row (native E₀) (physicalRadius q) (slot (some (.inl w))) B) :=
    VisitStackWholeTreeLocalFirstInput.actual (native E₀) i k hi l hl R P hTag hFib e hT hMixed false hLeft
  have rRight : Nonempty (Row (native E₀) (physicalRadius q) (slot (some (.inr w))) B) :=
    VisitStackWholeTreeLocalFirstInput.actual (native E₀) i k hi l hl R P hTag hFib e hT hMixed true hRight
  exact ⟨R,P,e,hTag,hReal,hFib,hSmooth,hUnit,hW,hSmall,hMix,hT,rLeft,rRight⟩

end
end ColdStartV13.VisitStackWholeTreeRealizedLocalRowPair
#print axioms ColdStartV13.VisitStackWholeTreeRealizedLocalRowPair.actual
