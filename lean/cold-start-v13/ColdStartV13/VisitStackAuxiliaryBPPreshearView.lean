import ColdStartV13.VisitStackAuxiliaryBPActualRootOriginalBundle
import ColdStartV13.VisitStackAuxiliaryBPActualRowView
import ColdStartV13.VisitTerminalRealizeInput
import ColdStartV13.VisitStackAuxiliaryBPTrueRowDifferentialBundle

namespace ColdStartV13.VisitStackAuxiliaryBPPreshearView
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitTerminalFullArrayPack (M getRow)
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot (rootVec)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag (rowVec insertPair)
open ColdStartV13.VisitStackAuxiliaryBPTrueRowPull (unobserved)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ComparisonTableTree (radius)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (actualW actualG rayPath)
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "packed" => ColdStartV13.VisitTerminalActualUpperLaw.pack

/-- The same raw array behind the true preshear derivative gives
the exact already priced root/local observed views after the
terminal shear. There is no requirement to transport observed
Gaussian components separately, and C₁ is the physical postchart. -/
theorem actual (D : Data d) (g₁ g₂ : ℝ)
    (C₀ C₁ : State d (M D.p h)≃State d (M D.p h))
    (θ₀ : X→X≃ᵐX) (θ : N D.p h→X→B≃ᵐB) (t : ℝ)
    (raw : State d (M D.p h)→ℝ)
    (c : N D.p h→State d (M D.p h)→X)
    (x : State d (M D.p h))
    (hc : ∀i,c i x = centerRay D.frame g₁ g₂ i.val
      (draw g₁ g₂ (VisitTerminalFullArrayPack.pack D.p h d x))) :
    let y := C₀ x
    let z := packed (C₁ x)
    let R₀ := getRow (d:=d) (p:=D.p) (h:=h) none
    let R := fun i : N D.p h=>(getRow (d:=d) (some (.inl i))).prod (getRow (some (.inr i)))
    let K := (fderiv ℝ raw (C₀.symm y)).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M D.p h) d))
    VisitStackAuxiliaryBPActualRootView.rootView D t C₁ θ₀ raw z=
      rootVec D t θ₀ (unobserved C₀ Prod.fst R₀ y) (K.comp (port (slot (p:=D.p) (h:=h) none))) ∧
    ∀i,VisitStackAuxiliaryBPActualRowView.localView D i g₁ g₂ C₁ (θ i) false raw z=
      rowVec D (radius D.q i.val.2.1 (rayPath i.val)) false (θ i)
        (unobserved C₀ (c i) (R i) y) (K.comp (insertPair i)) := by
  intro y z R₀ R K
  have hX : C₀.symm y=x := C₀.symm_apply_apply x
  constructor
  · have hR₀ : R₀ x=ComparisonPhysicalDraws.readBlock (slot (p:=D.p) (h:=h) none) x.2 := rfl
    rw [VisitStackAuxiliaryBPActualRootView.at_chart]
    simp only [unobserved,K,hX,hR₀]
    have hs : VisitStackAuxiliaryFullLabels.slot (p:=D.p) (h:=h) none=
        VisitTerminalAllLabels.slot (p:=D.p) (h:=h) none := rfl
    rw [hs]
  · intro i
    rw [VisitStackAuxiliaryBPActualRowView.at_chart]
    simp only [unobserved,K,hX,hc i]
    let b := VisitTerminalFullArrayPack.pack D.p h d x
    have hRead :
        (actualW i.val (draw g₁ g₂ b),actualG g₁ g₂ i.val (draw g₁ g₂ b))=R i x :=
      congrArg (fun q : VisitTerminalAllNodeTape.B D.p h d=>q.2 i) (realized g₁ g₂ b)
    rw [hRead]

end
end ColdStartV13.VisitStackAuxiliaryBPPreshearView
#print axioms ColdStartV13.VisitStackAuxiliaryBPPreshearView.actual
