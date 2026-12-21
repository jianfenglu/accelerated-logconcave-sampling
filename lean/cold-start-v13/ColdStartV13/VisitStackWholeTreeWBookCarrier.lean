import ColdStartV13.VisitStackActualThermalWitness
import ColdStartV13.VisitStackActualReferenceProduct
import ColdStartV13.VisitStackAuxiliaryFullChronology
import ColdStartV13.VisitStackWholeTreeSameRow
import ColdStartV13.VisitStackWholeTreeChronoFullTape
import ColdStartV13.VisitStackOriginalTaggedEndpoint

namespace ColdStartV13.VisitStackOriginalPhysicalWBook
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open ColdStartV13.VisitStackActualThermalWitness (actual_endpoint_fibre)
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds (scheduled_row_inputs)
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitAncestralStack ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup)
open scoped ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- Select precisely the original deterministic signed thermal Book
used by FullChronologyMomentum, before any source law, sample length,
or precision is used to attach its density. On every genuine raw
point its chronological output is the original physical readout. -/
theorem actual {A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x)
    (i k : Clock (s*A)) (hi : i∈rootIndices (s*A))
    (l : List (Clock (s*A))) (hl : l.length+1≤h)
    (u : UBox) (ν : Measure X) :
    let q := Precision.q A K
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hGrid := (scheduled_row_inputs hA hK hdy hCut).1
    let S := State d (M (s*A) h)
    let w := rayAt i l (Nat.le_of_succ_le hl)
    let r := fullSlots i hi (k::l) hl
    let hr := rows_nodup i hi (k::l) hl
    let ρ := radius q i l*noiseScale (time (s*A) (q^2) u.2.1) (tilt (q^2) (Precision.bits A K s) u.2.2)
    ∃ (R : Radii (l.length+1)) (P : Program X (l.length+1))
      (e : Tape X (l.length+1)≃Tape X (l.length+1))
      (j : Fin (l.length+2)→Tape X (l.length+1)→ℝ),
      Book ν R P ρ e j ∧ ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧
      ∀ a b (z : Input (s*A) (h+1) d) (y : S),
        VisitNativeTraceReinsertion.chart r hr e
          (write r y (rawTrace a b i z l,actualW w z,actualG a b w z)) =
          write r y (obsTrace F hGrid a b i z l (Nat.le_of_succ_le hl),actualLocalReadout F a b w u z) := by
  intro q F hGrid S w r hr ρ
  obtain ⟨R,P,_,hFib,_,_,_,_,_,hThermal,hTrace⟩ :=
    actual_endpoint_fibre hA hK hdy hCut hk hSC hU hLip x₀ hmode h i l (Nat.le_of_succ_le hl) u
  obtain ⟨e,J,hEq,he,hei,hD,_⟩ := VisitStackNativeDetBook.product P hFib
  obtain ⟨j,hBook⟩ := VisitStackActualReferenceProduct.of_native (μ:=ν) hThermal hD
  refine ⟨R,P,e,j,hBook,he,hei,?_⟩
  intro a b z y
  let a₀ : Tape X (l.length+1) := (rawTrace a b i z l,actualW w z,actualG a b w z)
  let a₁ : Tape X (l.length+1) :=
    (obsTrace F hGrid a b i z l (Nat.le_of_succ_le hl),actualLocalReadout F a b w u z)
  have hRow : e a₀=a₁ := (hEq a₀).trans (hTrace a b z)
  change VisitNativeTraceReinsertion.chart r hr e (write r y a₀)=write r y a₁
  exact (chart_write r hr e y a₀).trans (congrArg (write r y) hRow)

end
end ColdStartV13.VisitStackOriginalPhysicalWBook
#print axioms ColdStartV13.VisitStackOriginalPhysicalWBook.actual

namespace ColdStartV13.VisitStackWholeTreeChronoTestedInput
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
open ColdStartV13.VisitStackArrayScale (unitRadii)
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.ScheduledComparisonLaw
open scoped NNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- Transfer the actual signed chronological Book, not a replacement
law, to both original full-tree ports. Every priced radius and all
realized program fields are kept for the subsequent first/Hstar tests. -/
theorem actual {A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x)
    (i k : Clock (s*A)) (hi : i∈rootIndices (s*A)) (l : List (Clock (s*A)))
    (hl : l.length+1≤h)
    (g₁ g₂ t : ℝ) (u : UBox)
    (E₀ : ColdStartV13.VisitTerminalAllNodeTape.B (s*A) h d≃
      ColdStartV13.VisitTerminalAllNodeTape.B (s*A) h d)
    (C : State d (M (s*A) h)≃State d (M (s*A) h))
    (hC : C=native (E₀.trans (shearPack t)))
    (e : Tape X (l.length+1)≃Tape X (l.length+1)) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let S := State d (M (s*A) h)
    let w := atNode i hi l (by omega)
    let r := fullSlots i hi (k::l) hl
    let hr := rows_nodup i hi (k::l) hl
    (∀ b c (z : Input (s*A) (h+1) d) (y : S),
      VisitNativeTraceReinsertion.chart r hr e
        (write r y (rawTrace b c i z l,actualW w.val z,actualG b c w.val z)) =
        write r y (obsTrace F hp b c i z l (Nat.le_of_succ_le hl),
          actualLocalReadout F b c w.val u z)) →
    (∀y : S,(peek (slot (some (.inl w))) (C y),peek (slot (some (.inr w))) (C y))=
      actualLocalReadout F g₁ g₂ w.val u
        (draw g₁ g₂ (VisitTerminalFullArrayPack.pack (s*A) h d y))) →
    ∃ (R : Radii (l.length+1)) (P : Program X (l.length+1)),
      TaggedEndpoint (depth:=h) F i l R P ∧ Realized F hp R P ∧
      KnownFibres P ∧ smooth 3 P ∧ unitRadii R ∧ weightsOk (scaled R P) ∧
      smallBlocks (VisitStackScheduleNativeProbe.rowPrice A K hK) (scaled R P) ∧
      mixedBlocks (VisitStackScheduleNativeProbe.rowPrice A K hK) R P ∧
      (∀y,e y=VisitStackScaledPath.chart P y) ∧
      (∀y : S,readBlock (slot (some (.inl w))) (native E₀ y).2=
        readBlock (slot (some (.inl w))) (VisitNativeTraceReinsertion.chart r hr e y).2) ∧
      (∀y : S,readBlock (slot (some (.inr w))) (native E₀ y).2=
        readBlock (slot (some (.inr w))) (VisitNativeTraceReinsertion.chart r hr e y).2) := by
  intro F hp S w r hr hWrite hRows
  obtain ⟨R,P,hReal,hFib,hSmooth,hUnit,hW,hSmall,hMix,hTag,hTrace⟩ :=
    VisitStackOriginalTaggedEndpoint.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode h i l
      (Nat.le_of_succ_le hl) u
  let obs := fun b c z=>obsTrace F hp b c i z l (Nat.le_of_succ_le hl)
  have hChart := VisitStackWholeTreeChronoFullTape.exact_chart F i k hi l hl u e P
    obs hWrite hTrace g₁ g₂
  have hT (y : Tape X (l.length+1)) : e y=VisitStackScaledPath.chart P y := congrFun hChart y
  have hTape := VisitStackWholeTreeChronoFullTape.full_tape F i k hi l hl u e obs hWrite
  have hRead (z : Input (s*A) (h+1) d) :
      (e (rawTrace g₁ g₂ i z (k::l))).2=
        actualLocalReadout F g₁ g₂ (rayAt i l (Nat.le_of_succ_le hl)) u z :=
    congrArg (fun y : Tape X (l.length+1)=>y.2) (hTape g₁ g₂ z)
  obtain ⟨hLeft,hRight⟩ := VisitStackWholeTreeSameRow.actual F i k hi l hl g₁ g₂ t u E₀ C hC e hRead hRows
  exact ⟨R,P,hTag,hReal,hFib,hSmooth,hUnit,hW,hSmall,hMix,hT,hLeft,hRight⟩

end
end ColdStartV13.VisitStackWholeTreeChronoTestedInput
#print axioms ColdStartV13.VisitStackWholeTreeChronoTestedInput.actual
