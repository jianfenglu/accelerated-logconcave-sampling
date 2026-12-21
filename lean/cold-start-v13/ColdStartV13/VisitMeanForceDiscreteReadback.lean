import ColdStartV13.VisitMeanForceAncestralLiteralChronology
import ColdStartV13.VisitMeanForceNativeReadAppend
import ColdStartV13.VisitMeanForceTraceRestriction
import ColdStartV13.VisitMeanForceLocalGramAtPair
import ColdStartV13.VisitStackPureGlobalFirst

/-! Padded-tape readback of each native ancestral stack's discrete
Hessian mass. Every parent uses its original retained raw pair and
literal earlier chart center. -/
namespace ColdStartV13.VisitMeanForceDiscreteReadback
open MeasureTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitActualStackFullWitness
open ColdStartV13.VisitMeanForceTraceRestriction ColdStartV13.VisitImpulseCompactClockReads
open ColdStartV13.VisitMeanForceLeafDirection (leafCenter)
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackRawObservedEquation
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackPureInitialRowPrice
open ColdStartV13.VisitInitialFejerSupport ColdStartV13.ForceMixing
noncomputable section
variable {d p h Ht : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p (h+1)+1) d

def atParent (F : Frame p q L X) (μ : Measure X) (i : Root p) (l : List (Clock p))
    (x : X) (y : ArraySpace (Total p Ht+1) d) (z : X) : ℝ :=
  let r := radius q i.val l
  let hr := radius_bounds F.q_pos F.q_ceil i.val l
  let T := inputs F (reads p Ht d) i.val l (x,VisitCoefficientSplitArray.keep y)
  ∑ j : Cube p, smoothHessian μ (r*scale p (q^2) L j) (F.localSolve r hr.1 hr.2 T.1 T.2.1 T.2.2 j) z z

def tapeGram (F : Frame p q L X) (μ : Measure X) (i : Root p) (x : X) (y : ArraySpace (Total p Ht+1) d) (z : X) :
    List (Clock p) → ℝ
  | [] => ∑ j ∈ activeRoots p, smoothHessian μ (rootRadius p j) (F.rootSolve x (readBlock 0 y) j) z z
  | _::l => tapeGram F μ i x y z l + atParent F μ i l x y z

theorem parent_inputs (F : Frame p q L X) (i : Root p) (l : List (Clock p)) (hl : l.length < h)
    (P : Program X l.length)
    (hP : ∀ (g₁ g₂ : ℝ) (z : Input p (h+1) d),
      leafCenter P z.1.1 (unpack (rawTrace g₁ g₂ i.val z l)) = rawCenter F g₁ g₂ i.val l z)
    (x : X) (y : Y) :
    (leafCenter P x (traceLift i l hl.le y),readBlock (noiseAt i l hl) y,readBlock (activeAt i l hl) y)=
      inputs F (reads p (h+1) d) i.val l (x,VisitCoefficientSplitArray.keep y) := by
  let w := VisitTerminalAllNodeTape.atNode i.val i.property l hl
  have hW := (label_read w y).1
  have hG := (label_read w y).2
  rw [address_key i l hl] at hW hG
  have hCenter : leafCenter P x (traceLift i l hl.le y) =
      VisitCoefficientFreshPhysicalCenter.center F x i.val l y := by
    rw [true_read i l hl.le 1 1 x y]
    exact (hP 1 1 (compactDraw 1 1 x y)).trans (physical_center F 1 1 x y i l hl.le).symm
  exact Prod.ext hCenter (Prod.ext hW.symm hG.symm)

theorem actual (F : Frame p q L X) (μ : Measure X) (i : Root p) (l : List (Clock p))
    (hl : l.length ≤ h) (R : Radii l.length) (P : Program X l.length)
    (hP : LiteralChronology (depth:=h) F i.val l R P)
    (H : VisitStackProgramRoutes.Reads X l.length → X → ℝ) (hH : DiscreteH F μ R H)
    (x : X) (y : Y) (z : X) :
    H (nativeRead R P (x,traceLift i l hl y)) z = tapeGram F μ i x y z l := by
  induction hP with
  | nil f =>
    cases hH
    let P₀ : Program X 0 := Program.root (Quadrature.node ((2^p)^2) i.val/2) f
    let v₀ : Array X 0 := traceLift i [] hl y
    have hn : nativeRead .root P₀ (x,v₀) = ((x,readBlock 0 y) : X×X) := by
      calc
        _ = readInputs (scaled .root P₀) x ((forward .root) v₀)
              ((forward .root) (observedArray P₀ (x,v₀))) := by
          simp only [nativeRead,routed,ContinuousLinearMap.comp_apply,←routed_exact]
        _ = _ := rfl
    change initialGram F μ (nativeRead .root P₀ (x,v₀)) z z = _
    calc
      _ = initialGram F μ ((x,readBlock 0 y) : X×X) z z :=
        congrArg (fun v : X×X=>initialGram F μ v z z) hn
      _ = _ := initialGram_read F μ (x,readBlock 0 y) z
  | @append l R P j hTag r hr a b f hr₀ ha hb hParent ih =>
    have hlt : l.length < h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    cases hH with
    | append hH r' hr' hr1 u =>
      rename_i J
      rw [VisitMeanForceNativeReadAppend.exact_append]
      change J (nativeRead R P (x,traceLift i l hlt.le y)) z + VisitStackPureLocalRowPrice.localGram F hr hr1 μ u
          (leafCenter P x (traceLift i l hlt.le y),r • (readBlock (noiseAt i l hlt) y,readBlock (activeAt i l hlt) y)) z z =
        tapeGram F μ i x y z (j::l)
      rw [ih hlt.le J hH, VisitMeanForceLocalGramAtPair.actual]
      have hI := parent_inputs F i l hlt P hParent x y
      subst r
      simp only [tapeGram,atParent, ← hI]

end
end ColdStartV13.VisitMeanForceDiscreteReadback
#print axioms ColdStartV13.VisitMeanForceDiscreteReadback.parent_inputs
#print axioms ColdStartV13.VisitMeanForceDiscreteReadback.actual
