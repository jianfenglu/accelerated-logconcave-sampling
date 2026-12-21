import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainEndpointStarMaterial
import ColdStartV13.VisitStackAuxiliarySameNativeTree
import ColdStartV13.VisitStackAuxiliaryBPNativeShear

/-! The published all-tree terminal price is on the exact star selected
by `AllChartBook`, not on a new chronological Book or a new chart.
Deterministic realized inputs only identify the charts; all subsequent
measures are still the physical retained tape. -/
namespace ColdStartV13.V0808GainStarChartBinding
open VisitArrayConditioning VisitNativeAncestralDensity VisitNativeTraceRead VisitTraceExtension
open ClockScheduledHstarPrice (Data)
open VisitStackAuxiliaryFullLabels (M slot)
open VisitTerminalAllNodeTape (B N source)
open VisitTerminalFullArrayPack (native pack right_inv)
open VisitTerminalRealizeInput (draw realized)
open VisitContinuousReadoutGrowth (rootReadout)
open VisitLocalActualRayEnvelope (actualLocalReadout)
open VisitTerminalAllVisitChart (zeroGain)
open VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient factor)
open V0808GainEndpointStarMaterial (StarMaterial)
noncomputable section
variable {d h : ℕ}
local notation "S" C:max => State d (M (Data.p C) h)

/-- Readback coordinates of the exact old terminal post-shear chart. -/
def PostRows (C : Data d) (g₁ g₂ : ℝ) (F : S C ≃ S C) : Prop :=
  ∀ x : S C, let z := draw g₁ g₂ (pack C.p h d x)
    (F x).1 = rootReadout C.frame g₁ g₂ 1 z ∧
    (F x).1 = x.1 + (1/2 : ℝ) • peek (slot none) (F x) ∧
    ∀ w : N C.p h,
      (peek (slot (some (.inl w))) (F x),peek (slot (some (.inr w))) (F x)) =
        actualLocalReadout C.frame g₁ g₂ w.val zeroGain z

/-- Shearing the actual selected star gives all the original post-chart
coordinates, with every W/G mark and the same spare complement. -/
theorem post_rows (C : Data d) (H : C.H = h+1) (E : S C ≃ S C)
    (c : Fin (M C.p h) → ℝ) (hStar : StarMaterial C H E c) (g₁ g₂ : ℝ) :
    ∃ E₀ : B C.p h d ≃ B C.p h d, E = native E₀ ∧
      PostRows C g₁ g₂ (native (E₀.trans (shearPack (1/2)))) := by
  obtain ⟨E₀,hE,_hc,_hSmooth,_hInv,hReads⟩ := hStar
  refine ⟨E₀,hE,?_⟩
  intro x z
  let y := E₀ (source g₁ g₂ z)
  let F := native (E₀.trans (shearPack (1/2)))
  obtain ⟨hX,_,hRoot,hRows⟩ := hReads g₁ g₂ z
  have hPack : pack C.p h d (F x) = shearPack (1/2) y := by
    change pack C.p h d (F x) = (E₀.trans (shearPack (1/2))) (source g₁ g₂ z)
    rw [show source g₁ g₂ z = pack C.p h d x from realized g₁ g₂ _]
    exact read_replace _ _ (right_inv C.p h d) (E₀.trans (shearPack (1/2))) x
  have h0 : (F x).1 = y.1.1 + (1/2 : ℝ) • y.1.2 :=
    congrArg (fun v : B C.p h d => v.1.1) hPack
  have h1 : peek (slot none) (F x) = y.1.2 :=
    congrArg (fun v : B C.p h d => v.1.2) hPack
  have h2 (w : N C.p h) :
      (peek (slot (some (.inl w))) (F x),peek (slot (some (.inr w))) (F x)) = y.2 w :=
    congrArg (fun v : B C.p h d => v.2 w) hPack
  have hx : y.1.1 = x.1 := hX
  have hr : rootReadout C.frame g₁ g₂ 1 z = x.1 + (1/2 : ℝ) • y.1.2 := hRoot
  refine ⟨h0.trans ?_, by rw [h0,h1,hx], fun w => (h2 w).trans (hRows w)⟩
  exact (congrArg (fun u : Space d => u+(1/2:ℝ) • y.1.2) hx).trans hr.symm

/-- Any physical stock selector with the same terminal rows prices the
actual star on the identical pre- and post-shear equivs. No equality merely
on a frozen row, chart image law, or separate likelihood is assumed. -/
theorem actual (C : Data d) (H : C.H = h+1) (E : S C ≃ S C)
    (c : Fin (M C.p h) → ℝ) (hStar : StarMaterial C H E c)
    (F₀ : B C.p h d ≃ B C.p h d) (g₁ g₂ : ℝ)
    (hRows : PostRows C g₁ g₂ (native (F₀.trans (shearPack (1/2))))) :
    E = native F₀ := by
  obtain ⟨E₀,hE,hErows⟩ := post_rows C H E c hStar g₁ g₂
  let E₁ := native (E₀.trans (shearPack (1/2)))
  let F₁ := native (F₀.trans (shearPack (1/2)))
  have he : E₁ = F₁ := VisitStackAuxiliarySameNativeTree.final E₁ F₁
    ⟨E₀.trans (shearPack (1/2)),rfl⟩ ⟨F₀.trans (shearPack (1/2)),rfl⟩
    (fun x=>(hErows x).2.1) (fun x=>(hRows x).2.1)
    (fun x=>(hErows x).1.trans (hRows x).1.symm)
    (fun x w=>((hErows x).2.2 w).trans ((hRows x).2.2 w).symm)
  rw [hE]
  apply Equiv.ext
  intro x
  have hPostAt := congrArg (fun e : S C ≃ S C => e x) he
  change native (E₀.trans (shearPack (1/2))) x = native (F₀.trans (shearPack (1/2))) x at hPostAt
  have ee : shearAmbient (p:=C.p) (h:=h) (1/2) (native E₀ x) =
      shearAmbient (p:=C.p) (h:=h) (1/2) (native F₀ x) :=
    (congrFun (factor E₀ (1/2)) x).symm.trans (hPostAt.trans (congrFun (factor F₀ (1/2)) x))
  have ha := congrArg (fun z : S C => z.2) ee
  change (native E₀ x).2 = (native F₀ x).2 at ha
  have hp : peek (slot (p:=C.p) (h:=h) none) (native E₀ x) =
      peek (slot (p:=C.p) (h:=h) none) (native F₀ x) :=
    congrArg (fun a => ColdStartV13.ComparisonPhysicalDraws.readBlock
      (d:=d) (slot (p:=C.p) (h:=h) none) a) ha
  have hx := congrArg Prod.fst ee
  change (native E₀ x).1 + (1/2 : ℝ) • peek (slot none) (native E₀ x) =
    (native F₀ x).1 + (1/2 : ℝ) • peek (slot none) (native F₀ x) at hx
  rw [hp] at hx
  exact Prod.ext (add_right_cancel hx) ha

end
end ColdStartV13.V0808GainStarChartBinding
#assert_standard_axioms ColdStartV13.V0808GainStarChartBinding.post_rows
#assert_standard_axioms ColdStartV13.V0808GainStarChartBinding.actual
#print axioms ColdStartV13.V0808GainStarChartBinding.actual
