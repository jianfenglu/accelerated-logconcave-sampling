import ColdStartV13.VisitPostChartPhysicalRaw
import ColdStartV13.VisitPostChartNative
import ColdStartV13.VisitPostChartSpatial
import ColdStartV13.VisitTerminalPhysicalPrice
import ColdStartV13.VisitActualTameRetained
namespace ColdStartV13.VisitPostChartAllVisits
open Set MeasureTheory
open ColdStartV13.VisitStackPriceCalculus
open scoped NNReal
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalActualTreeShear ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitTerminalAllVisitChart
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableBounds ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitContinuousReadoutGrowth
open ColdStartV13.ExponentialSquareMoment ColdStartV13.RelativeDeBruijn

open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitPostChartPhysicalRaw ColdStartV13.VisitPostChartSpatial
open Module InnerProductSpace
open scoped ENNReal Gradient
noncomputable section
set_option maxHeartbeats 1100000
theorem actual {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hmode:∀x,U x₀≤U x) (depth:ℕ) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let n := M p depth
    let last := Fin.last (physicalCount p depth+size p depth)
    ∃ (C:State d n≃State d n) (Linv H:ℝ≥0),ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (∀x,‖fderiv ℝ C.symm (C x)‖≤(Linv:ℝ)) ∧ (∀x,‖fderiv ℝ (fderiv ℝ (⇑C)) x‖≤(H:ℝ)) ∧
      (∀x,peek last (C x)=peek last x) ∧ (∀x w,C (x+atom last w)=C x+atom last w) ∧
      (∀ g₁ g₂ x,let z := draw g₁ g₂ (pack p depth d x)
        (C x).1=rootReadout F g₁ g₂ 1 z ∧ (C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x) ∧
        ∀w:N p depth,(peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x)) =
          actualLocalReadout F g₁ g₂ w.val zeroGain z) ∧

      ∀ {ξ:ℝ} (_:0<ξ) (history:ℕ→ℝ×ℝ) (jstep time:ℕ) (g₁ g₂:ℝ)
        (ζ:Fin (paddedRows p (depth+1) (size p depth) g₁ g₂).length→ℝ) (_:∀i,0≤ζ i) (_:∀i,ζ i≤1)
        {v:ℝ} (_:10≤v),
        let hh:=congrArg (·+1) (paddedRows_length p (depth+1) (size p depth) g₁ g₂)
        let μ:=reindex hh (rawLaw F depth ξ history jstep (depth+1) (size p depth) time g₁ g₂ (paths p depth) ζ v)
        let Q:=price (finrank ℝ (Space d)+finrank ℝ (ArraySpace n d)) Linv H (ENNReal.ofReal (rawCap d n ξ))
        ∃g,μ.map C=densityLaw (vol d n) g ∧ ContDiff ℝ 2 g ∧ (∀z,0<g z) ∧ fourth (μ.map C) g≤Q ∧
          ∀(J:ArraySpace n d→Space d→ℝ), (∀e,Differentiable ℝ (J e)) → ∀(b:ArraySpace n d→Space d) (c:ArraySpace n d→ℝ),
            let s:=fun z:State d n=>gradient (fun x=>Real.log (g (x+b z.2,z.2))+J z.2 x+c z.2) (z.1-b z.2)-gradient (J z.2) (z.1-b z.2)
            (∫⁻z,ENNReal.ofReal (‖s z‖^4) ∂μ.map C)≤Q := by
  intro p F n last
  obtain ⟨C,hC,hI,_,⟨L,H,hL,hH⟩,hfix,heq,htrue,_⟩:=VisitTerminalPhysicalPrice.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode depth
  refine ⟨C,L,H,hC,hI,fun x=>hL (C x),hH,hfix,heq,htrue,?_⟩
  intro ξ hξ hist j tm g₁ g₂ ζ h0 h1 v hv hh μ Q
  let P:=rawLaw F depth ξ hist j (depth+1) (size p depth) tm g₁ g₂ (paths p depth) ζ v
  let : IsProbabilityMeasure P:=VisitActualTameRetained.rawLaw_probability F depth ξ hist j (depth+1) (size p depth) tm g₁ g₂ (paths p depth) ζ v
  have hp:=VisitPostChartPhysicalRaw.native F depth hξ hist j (depth+1) (size p depth) tm (scheduled_row_inputs hA hK hdy hCut).1 g₁ g₂ (paths p depth) (paths_inj p depth) ζ h0 h1 hv
  have hpc : ∃f,P=densityLaw (vol d ((paddedRows p (depth+1) (size p depth) g₁ g₂).length+1)) f ∧ ContDiff ℝ 2 f ∧ (∀z,0<f z) ∧ fourth P f≤ENNReal.ofReal (rawCap d n ξ) := by
    obtain ⟨f,hm,hD,hpos,hq⟩:=hp
    refine ⟨f,hm,hD,hpos,?_⟩
    exact hq.trans_eq (congrArg (fun k:ℕ=>ENNReal.ofReal (rawCap d k ξ)) hh)
  obtain ⟨g,hm,hReg,hpos,hq⟩:=VisitPostChartNative.reindexed hh P hpc C hC hI L.2 H.2 (fun x=>hL (C x)) hH
  exact ⟨g,hm,hReg,hpos,hq,fun J hJ b c=>(absolute_fourth (μ.map C) g (hReg.differentiable (by norm_num)) hpos J hJ b c).trans hq⟩
end
end ColdStartV13.VisitPostChartAllVisits
#print axioms ColdStartV13.VisitPostChartAllVisits.actual



