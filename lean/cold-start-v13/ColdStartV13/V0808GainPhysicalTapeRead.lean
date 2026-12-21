import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainPhysicalSlots
import ColdStartV13.VisitTerminalFullArrayPack
import ColdStartV13.VisitTerminalRealizeInput

namespace ColdStartV13.V0808GainPhysicalTaggedRead
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.V0808GainPhysicalSlots (fullSlots rows_nodup atNode)
open ColdStartV13.VisitTerminalAllNodeTape (gather gather_source source)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.ComparisonPhysicalDraws
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => State d (M p h)
local notation "B" => ColdStartV13.VisitTerminalAllNodeTape.B p h d
local notation "packed" => ColdStartV13.VisitTerminalFullArrayPack.pack

/-- A native ambient chronological restriction is exactly the
already named full-tree gather, with the actual W and G tags. -/
theorem pack_gather (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length≤h) (y : S) :
    (fullSlots i hi l hl).pack y=gather i hi l hl (packed p h d y) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    let hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    change ((fullSlots i hi l hl'.le).pack y,
      (peek (slot (some (.inl (atNode i hi l hl')))) y,
        peek (slot (some (.inr (atNode i hi l hl')))) y))=
      (gather i hi l hl'.le (packed p h d y),
        (packed p h d y).2 (ColdStartV13.VisitTerminalAllNodeTape.atNode i hi l hl'))
    exact Prod.ext (ih hl'.le) rfl

/-- Genuine deterministic realization is used only for a pointwise
output identity, never as a replacement for the original source law. -/
theorem pack_draw (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length≤h) (g₁ g₂ : ℝ) (y : S) :
    (fullSlots i hi l hl).pack y=
      rawTrace g₁ g₂ i (draw g₁ g₂ (packed p h d y)) l := by
  let u : B := packed p h d y
  calc
    _=gather i hi l hl u := pack_gather i hi l hl y
    _=gather i hi l hl (source g₁ g₂ (draw g₁ g₂ u)) :=
      congrArg (gather i hi l hl) (realized g₁ g₂ u).symm
    _=_ := gather_source i hi l hl g₁ g₂ (draw g₁ g₂ u)

/-- Chart equality on the original raw tape is literal equality. The
deterministic realization only witnesses surjectivity of a finite read;
it does not change the probability law. -/
theorem chart_ext (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length≤h) (g₁ g₂ : ℝ) (e f : Tape X l.length≃Tape X l.length)
    (he : ∀ z : Input p (h+1) d, e (rawTrace g₁ g₂ i z l)=f (rawTrace g₁ g₂ i z l)) :
    e=f := by
  apply Equiv.ext
  intro a
  let s := fullSlots i hi l hl
  let y : S := s.fill a
  let z : Input p (h+1) d := draw g₁ g₂ (packed p h d y)
  have hp : s.pack y=a := DFunLike.congr_fun (pack_fill s (rows_nodup i hi l hl)) a
  have hraw : rawTrace g₁ g₂ i z l=a :=
    (pack_draw i hi l hl g₁ g₂ y).symm.trans hp
  simpa only [hraw] using he z

end
end ColdStartV13.V0808GainPhysicalTaggedRead
namespace ColdStartV13.V0808GainPhysicalTaggedRead.Raw
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitAncestralStack ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitStackProgramRoutes (Array unpack)
open ColdStartV13.VisitStackTapeIso (splitCLM split_second)
open ColdStartV13.VisitNativeChronologicalBridge (selectPair selectArray select_pair)
noncomputable section
variable {d p h : ℕ}
local notation "X" => Space d
local notation "S" => State d (M p h)

/-- The tested chronological array read at a genuine native raw point
is the exact original algorithmic trace. This deterministic equality
does not replace the law on the full raw array. -/
theorem actual (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length≤h) (g₁ g₂ : ℝ) (y : S) :
    let r := fullSlots i hi l hl
    let z := draw g₁ g₂ (pack p h d y)
    selectArray r y.2=unpack (rawTrace g₁ g₂ i z l) := by
  intro r z
  have hP : r.pack y=rawTrace g₁ g₂ i z l :=
    V0808GainPhysicalTaggedRead.pack_draw i hi l hl g₁ g₂ y
  have hQ : selectPair r y=(y.1,selectArray r y.2) :=
    select_pair r y.1 y.2
  have hA : (selectPair r y).2=unpack (r.pack y) :=
    split_second l.length (r.pack y)
  exact (congrArg (fun u : X×Array X l.length=>u.2) hQ).symm.trans
    (hA.trans (congrArg (unpack (E:=X)) hP))

end
end ColdStartV13.V0808GainPhysicalTaggedRead.Raw
#print axioms ColdStartV13.V0808GainPhysicalTaggedRead.Raw.actual


#assert_standard_axioms ColdStartV13.V0808GainPhysicalTaggedRead.pack_draw
#assert_standard_axioms ColdStartV13.V0808GainPhysicalTaggedRead.chart_ext
#assert_standard_axioms ColdStartV13.V0808GainPhysicalTaggedRead.Raw.actual
