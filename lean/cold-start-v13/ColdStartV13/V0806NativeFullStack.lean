import ColdStartV13.VisitStackOriginalSelectedCombinedStack
import ColdStartV13.VisitStackOriginalAtPreshearFirst
import ColdStartV13.VisitStackInverseDefect
import ColdStartV13.StandardAxiomAudit
namespace ColdStartV13.V0806NativeFullStack
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitTerminalAllNodeTape (B N level)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient)
open ColdStartV13.VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open scoped ENNReal ContDiff BigOperators
noncomputable section

/-- The manuscript's forward and inverse bounds and the frozen Hilbert–Schmidt estimate,
on a specified pre-shear chart. No time, word, history, or chart is reselected. -/
def Geometry {d : ℕ} (D : Data d) (H : D.H=(D.H-1)+1)
    (E₀ : B D.p (D.H-1) d≃B D.p (D.H-1) d) : Prop :=
    let X := Space d
    let h := D.H-1
    let T := State d (M D.p h)
    let C₀ := native E₀
    let r := physicalRadius D.q (p:=D.p) (h:=h)
    let hr := fun i=>(bounds D.frame i).1.ne'
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) r hr)
    let G := (L.symm.toEquiv.trans C₀).trans L.toEquiv
    (∀ y : T,(C₀ y).1=y.1) ∧ LipschitzWith 2 G.symm ∧
    (∀ y : T,‖fderiv ℝ (fun w : T=> G.symm w) y‖≤2) ∧
    (∀ y : T,‖fderiv ℝ (fun w : T=>(C₀ (L.symm w)).2-(L.symm w).2) y‖≤
      528482304*D.q⁻¹^12*D.a) ∧
    (∀ y : T,‖fderiv ℝ (fun w : T=>(L.symm (G.symm w)).2-(L.symm w).2) y‖≤
      2*(528482304*D.q⁻¹^12*D.a)) ∧
    ∀ t∈Icc (0:ℝ) (1/2),∀ (u : D.ClockChoice) (x z : X)
      (y : ArraySpace (Total D.p D.H+1) d) (v : Fin (M D.p h)→ℝ),
      (∑j,(v j)^2≤4) → ∀ {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X),
      let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun k=>Total D.p k+1) H) ▸ y
      let raw : T := (x,keep (select (p:=D.p) (h:=h)) y')
      let B := weighted t (fun j=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t u x j y z))
      let W := fun w : X=>dArray C₀ (C₀.symm (w,(C₀ raw).2)) (lift v z)-lift v z
      ENNReal.ofReal (‖dArray C₀ raw (lift v z)-lift v z‖^2+
        hsSq basis (fderiv ℝ (fun w=>scale r hr (W w)) x))≤
        2*(ENNReal.ofReal (D.q⁻¹^100*D.a)*B)


theorem of_chart {d : ℕ} (D : Data d) (H : D.H=(D.H-1)+1) :
    let h := D.H-1
    let T := State d (M D.p h)
    ∀ (Cpost : T≃T) (E₀ : B D.p h d≃B D.p h d),
      Cpost=native (E₀.trans (shearPack (1/2))) →
      ContDiff ℝ 3 (native E₀) → ContDiff ℝ 3 (native E₀).symm →
      (∀(g₁ g₂ : ℝ) (x : T),let z:=draw g₁ g₂ (pack D.p h d x)
        (Cpost x).1=rootReadout D.frame g₁ g₂ 1 z ∧
        (Cpost x).1=x.1+(1/2:ℝ) • peek (slot none) (Cpost x) ∧
        ∀w : N D.p h,
          (peek (slot (some (.inl w))) (Cpost x),peek (slot (some (.inr w))) (Cpost x))=
            actualLocalReadout D.frame g₁ g₂ w.val zeroGain z) →
      Geometry D H E₀ := by
  intro h T Cpost E₀ hChart hC₀ hI₀ hRows
  let g₁ : ℝ := 0
  let g₂ : ℝ := 0
  have hY (x : T) := (hRows g₁ g₂ x).1
  have hZ (x : T) := (hRows g₁ g₂ x).2.1
  have hRow (x : T) := (hRows g₁ g₂ x).2.2
  obtain ⟨hPos,hFirst,hInv⟩ := VisitStackOriginalAtPreshearFirst.actual D g₁ g₂ Cpost E₀ hChart hY hZ hRow
  refine ⟨hPos,hInv,(fun _=>norm_fderiv_le_of_lipschitz ℝ hInv),hFirst,?_,?_⟩
  · exact VisitStackInverseDefect.conjugatedInverse _ _ (hC₀.differentiable (by norm_num))
      (hI₀.differentiable (by norm_num)) hFirst hInv
  · intro t ht u x z y v hv I hI' basis
    exact VisitStackOriginalSelectedCombinedStack.actual D g₁ g₂ ht u (stdGaussian (Space d)) H Cpost E₀ hChart
      (hC₀.of_le (by norm_num)) (hI₀.differentiable (by norm_num)) hInv hPos hY hZ hRow x z y v hv basis
end
end ColdStartV13.V0806NativeFullStack
#assert_standard_axioms ColdStartV13.V0806NativeFullStack.of_chart
#print axioms ColdStartV13.V0806NativeFullStack.of_chart
