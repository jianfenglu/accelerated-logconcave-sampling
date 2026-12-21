import ColdStartV13.VisitStackWholeTreePhysicalInverse
import ColdStartV13.VisitStackWholeTreePhysicalRadius
import ColdStartV13.VisitStackOriginalTaggedEndpoint
import ColdStartV13.VisitStackOriginalFullW

namespace ColdStartV13.VisitStackWholeTreeLocalFirstInput
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitStackWholeTreePhysicalRadius (physicalRadius on_append)
open ColdStartV13.VisitStackWholeTreePhysicalInverse (Row)
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.VisitStackOriginalFullW (fitted_eq)
open scoped NNReal
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => State d (M p h)

/-- Install a *real* chronological Book endpoint as the physical
first-operator input at either tagged local port of the full tree.
The chart and global diagonal are both the literal original maps. -/
theorem actual {F : Frame p q L X} (C : S≃S)
    (i k : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length+1≤h)
    (R : Radii (l.length+1)) (P : Program X (l.length+1))
    (hTag : TaggedEndpoint (depth:=h) F i l R P) (hFibs : KnownFibres P)
    (e : Tape X (l.length+1)≃Tape X (l.length+1))
    (hTape : ∀y,e y=VisitStackScaledPath.chart P y)
    {B : NNReal} (hMixed : LipschitzWith B (mixedDisp R P)) (b : Bool) :
    let w := atNode i hi l (by omega)
    let r := fullSlots i hi (k::l) hl
    let hr := rows_nodup i hi (k::l) hl
    let s := if b then slot (some (.inr w)) else slot (some (.inl w))
    (∀y,readBlock s (C y).2=readBlock s (VisitNativeTraceReinsertion.chart r hr e y).2) →
    Nonempty (Row C (physicalRadius q) s B) := by
  intro w r hr s hRow
  have hSame : ∀y : S,readBlock s (C y).2=
      readBlock s (VisitNativeTraceReinsertion.chart r hr e y).2 := hRow
  let j : Idx (l.length+1) := Sum.inr b
  have hLabel : label r j=s := by cases b <;> rfl
  obtain ⟨c,hX,hObs,_,_⟩ := native_equiv P hFibs
  have hChart : VisitNativeTraceReinsertion.chart r hr e=fullFor r hr c :=
    fitted_eq r hr P e c hTape hX hObs
  have hRadius (j : Idx (l.length+1)) : physicalRadius q (label r j)=relativeRadius R j := by
    cases hTag with
    | append hP r₀ hr₀ a b f hRad hParent =>
      exact on_append (k:=k) hi hP hl r₀ hr₀ hRad j
  have hMatch (y : S) : readBlock (label r j) (C y).2=readBlock (label r j) (fullFor r hr c y).2 := by
    rw [hLabel,←hChart]
    exact hSame y
  exact ⟨⟨l.length+1,r,hr,R,P,c,j,hLabel,hX,hObs,hMatch,hRadius,hMixed⟩⟩

end
end ColdStartV13.VisitStackWholeTreeLocalFirstInput
#print axioms ColdStartV13.VisitStackWholeTreeLocalFirstInput.actual
