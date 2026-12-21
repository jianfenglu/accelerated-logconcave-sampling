import ColdStartV13.VisitPostChartAbsoluteCompletion
import ColdStartV13.VisitTerminalSharpAll
import ColdStartV13.VisitPostChartPhysicalRaw
import ColdStartV13.VisitPostChartNative
import ColdStartV13.VisitPostChartSpatial
import ColdStartV13.VisitTerminalPhysicalPrice
import ColdStartV13.VisitActualTameRetained
namespace ColdStartV13.VisitPostChartManuscript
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
open ColdStartV13.VisitPostChartEveryStep ColdStartV13.VisitPostChartManuscriptCost ColdStartV13.VisitPostChartGeometricCost
open ColdStartV13.VisitTerminalSharpShear ColdStartV13.VisitTerminalSharpTree ColdStartV13.VisitTerminalBlockPrice
theorem absolute : ∃ C₀:ℕ,∀{A B d:ℕ} {ε κ:ℝ} (_:16*(B+10)≤A) (hk:1≤κ) (_:κ≤Precision.size d ε ^ B)
    {U:Space d→ℝ} (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:Space d) (hmode:∀x,U x₀≤U x),
    let s:=Precision.depthExponent A (Precision.size d ε)
    let K:=2^s
    let L:=Precision.bits A K s
    let depth:=K/2-1
    let p:=s*A
    let n:=M p depth
    let last:=Fin.last (physicalCount p depth+VisitTerminalAllLabels.size p depth)
    ∃(C:State d n≃State d n) (F:ComparisonTableTree.Frame p (Precision.q A K) (L:ℝ) (Space d)),
      (∃(hA:90≤A) (hK:16≤K) (hc:A^2≤K),F=posteriorFrame hA hK rfl hc hk hSC hU hLip x₀ hmode) ∧
      ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (∀x,peek last (C x)=peek last x) ∧ (∀x w,C (x+atom last w)=C x+atom last w) ∧
      (∀ g₁ g₂ x,let z := draw g₁ g₂ (pack p depth d x)
        (C x).1=rootReadout F g₁ g₂ 1 z ∧ (C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x) ∧
        ∀w:N p depth,(peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x)) =
          actualLocalReadout F g₁ g₂ w.val zeroGain z) ∧
      ∀(history:ℕ→ℝ×ℝ) (jstep time:ℕ) (g₁ g₂:ℝ)
        (ζ:Fin (paddedRows p (depth+1) (VisitTerminalAllLabels.size p depth) g₁ g₂).length→ℝ) (_:∀i,0≤ζ i) (_:∀i,ζ i≤1)
        {v:ℝ} (_:10≤v),
        let hh:=congrArg (·+1) (paddedRows_length p (depth+1) (VisitTerminalAllLabels.size p depth) g₁ g₂)
        let μ:=reindex hh (allRaw F depth (Precision.ξ A K κ) history jstep (depth+1) (VisitTerminalAllLabels.size p depth) time g₁ g₂ (paths p depth) ζ v)
        ∃g,μ.map C=densityLaw (vol d n) g ∧ ContDiff ℝ 2 g ∧ (∀z,0<g z) ∧
          ∀(J:ArraySpace n d→Space d→ℝ), (∀e,Differentiable ℝ (J e)) → ∀(b:ArraySpace n d→Space d) (c:ArraySpace n d→ℝ),
            let s:=fun z:State d n=>gradient (fun x=>Real.log (g (x+b z.2,z.2))+J z.2 x+c z.2) (z.1-b z.2)-gradient (J z.2) (z.1-b z.2)
            Integrable (fun z=>‖s z‖^4) (μ.map C) ∧ (∫z,‖s z‖^4 ∂μ.map C)≤(2:ℝ)^(L*C₀) := by
  obtain ⟨C₀,hbudget⟩:=VisitPostChartManuscriptCost.quantitative 20
  refine ⟨C₀,?_⟩
  intro A B d ε κ hAB hk hm U hSC hU hLip x₀ hmode s K L depth p n last
  have hA:90≤A:=by omega
  have hc:A^2≤K:=(Precision.selected_fit A (Precision.size d ε)).1
  have hK:16≤K:=by nlinarith
  have hTy:K=2^s:=rfl
  let F:= posteriorFrame hA hK hTy hc hk hSC hU hLip x₀ hmode
  obtain ⟨C,hC,hI,hD,hH,hfix,he,htrue,_⟩:=VisitTerminalSharpPhysical.actual hA hK hTy hc hk hSC hU hLip x₀ hmode depth (by dsimp [depth];omega)
  refine ⟨C,F,⟨hA,hK,hc,rfl⟩,hC,hI,hfix,he,htrue,?_⟩
  intro hist j tm g₁ g₂ ζ h0 h1 v hv hh μ
  let l:= 1+9*((n:ℝ)+1)
  let h:=((n:ℝ)+1)*(cap A K hK:ℝ)
  have hl:0≤l:=by dsimp [l];positivity
  have hhs:0≤h:=by dsimp [h];positivity
  have hg:=VisitPostChartGeometricCost.physical hA hK hTy hc
  have hξ : 0<Precision.ξ A K κ :=(VisitPostChartClockRank.parameters hAB (zero_le_one.trans hk) hm).2.1
  have hhcap : h≤((2:ℝ)^L)^20 := by
    change ((n:ℝ)+1)*(cap A K hK:ℝ)≤_
    simpa only [cap,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] using hg.2
  have hcost:=hbudget hAB (zero_le_one.trans hk) hm hl hg.1 hhs hhcap
  obtain ⟨g,hμ,hreg,hpos,hfour,_⟩:=VisitPostChartGeneralCertificate.produce hA hK hTy hc hk hSC hU hLip x₀ hmode C hC hI hl hhs (fun x=>hD (C x)) hH hξ hist j tm g₁ g₂ ζ h0 h1 hv
  exact ⟨g,hμ,hreg,hpos,fun J hJ b c=>VisitPostChartSpatialLaw.real_bound (μ.map C) g hreg hpos J hJ b c (hfour.trans hcost) (by positivity)⟩
end
end ColdStartV13.VisitPostChartManuscript
#print axioms ColdStartV13.VisitPostChartManuscript.absolute
