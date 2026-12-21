import ColdStartV13.VisitStackAuxiliarySameNativeTree
import ColdStartV13.VisitTerminalAllVisitChart
import ColdStartV13.VisitTerminalRealizeInput
import ColdStartV13.VisitTerminalAllLayers

namespace ColdStartV13.VisitStackAuxiliaryOriginalDeckSame
open Set
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLayers
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTerminalRealizeInput ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitTerminalActualTreeShear (shear)
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "T" => State d (M p h)
local notation "S" => B p h d

/-- Compose the actual local descendants-first chart with the original
initial pair shear, leaving the same compact complement. This must
equal the C behind the native terminal density pointwise, not merely
give a second chart with a comparable law. -/
theorem actual (F : Frame p q L X) (g₁ g₂ : ℝ) (C : T≃T)
    (hC : ∃ E : S≃S,C=native E)
    (center : N p h→S→X) (φ : N p h→X→(X×X)≃(X×X)) (θ : X→X≃X)
    (hY : ∀x,(C x).1=rootReadout F g₁ g₂ 1 (draw g₁ g₂ (pack p h d x)))
    (hZ : ∀x,(C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x))
    (hRows : ∀x (w : N p h),
      (peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
        actualLocalReadout F g₁ g₂ w.val zeroGain (draw g₁ g₂ (pack p h d x)))
    (hθ : ∀ z : Input p (h+1) d,
      z.1.1+(1/2:ℝ) • θ z.1.1 (comparisonZ g₁ g₂ z)=rootReadout F g₁ g₂ 1 z)
    (hφ : ∀ z : Input p (h+1) d,∀ w:N p h,
       (full level center φ h (source g₁ g₂ z)).2 w=actualLocalReadout F g₁ g₂ w.val zeroGain z) :
    let E := (full level center φ h).trans
      (Equiv.prodCongr ((extend (Equiv.refl X) (id : X→X) θ).trans (shear (1/2)))
        (Equiv.refl (N p h→X×X)))
    C=native E := by
  intro E
  let D := native E
  have hRead (x : T) : pack p h d (D x)=E (pack p h d x) :=
    read_replace _ _ (right_inv p h d) E x
  have hRaw (x : T) : source g₁ g₂ (draw g₁ g₂ (pack p h d x))=pack p h d x := realized _ _ _
  have hbase (x : T) : (full level center φ h (pack p h d x)).1=(pack p h d x).1 :=
    unchanged level center φ h _
  have hYD (x : T) :
      (D x).1=rootReadout F g₁ g₂ 1 (draw g₁ g₂ (pack p h d x)) := by
    have hYield := congrArg (fun u : S=>u.1.1) (hRead x)
    change (D x).1=
      (full level center φ h (pack p h d x)).1.1+
      (1/2:ℝ) • θ (full level center φ h (pack p h d x)).1.1
        (full level center φ h (pack p h d x)).1.2 at hYield
    rw [hbase] at hYield
    have ht := hθ (draw g₁ g₂ (pack p h d x))
    rw [show (draw g₁ g₂ (pack p h d x)).1.1=(pack p h d x).1.1 from rfl,
      show comparisonZ g₁ g₂ (draw g₁ g₂ (pack p h d x))=(pack p h d x).1.2 from
        congrArg (fun z : S=>z.1.2) (hRaw x)] at ht
    exact hYield.trans ht
  have hZD (x : T) : (D x).1=x.1+(1/2:ℝ) • peek (slot none) (D x) := by
    have hx := congrArg (fun u : S=>u.1) (hRead x)
    have h₁ : (D x).1=(full level center φ h (pack p h d x)).1.1+
        (1/2:ℝ) • θ (full level center φ h (pack p h d x)).1.1
          (full level center φ h (pack p h d x)).1.2 := congrArg Prod.fst hx
    have h₂ : peek (slot none) (D x)=
        θ (full level center φ h (pack p h d x)).1.1
          (full level center φ h (pack p h d x)).1.2 := congrArg Prod.snd hx
    rw [h₁,h₂,hbase]
    rfl
  refine VisitStackAuxiliarySameNativeTree.final C D hC ⟨E,rfl⟩ hZ hZD
    (fun x=>(hY x).trans (hYD x).symm) ?_
  intro x w
  have hw : (peek (slot (some (.inl w))) (D x),peek (slot (some (.inr w))) (D x))=
      (full level center φ h (pack p h d x)).2 w := congrArg (fun z : S=>z.2 w) (hRead x)
  have he := hφ (draw g₁ g₂ (pack p h d x)) w
  rw [hRaw x] at he
  exact (hRows x w).trans (hw.trans he).symm

end
end ColdStartV13.VisitStackAuxiliaryOriginalDeckSame
#print axioms ColdStartV13.VisitStackAuxiliaryOriginalDeckSame.actual
