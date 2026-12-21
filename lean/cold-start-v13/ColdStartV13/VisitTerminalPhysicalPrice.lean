import ColdStartV13.VisitTerminalShearPrice
import ColdStartV13.VisitTerminalFullArrayPack
import ColdStartV13.VisitTerminalRealizeInput
import ColdStartV13.VisitTerminalUnitMoment
namespace ColdStartV13.VisitTerminalPhysicalPrice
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
noncomputable section
set_option maxHeartbeats 1300000
/-- The *same* ambient chart works on every literal input, every admissible gain
reduction, and the full precision physical source. Its action at every native array is
the original terminal impulse/tree code evaluated at the corresponding concrete input.
The original spare is both preserved and translation-equivariant. -/
theorem actual {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hmode:∀x,U x₀≤U x) (depth:ℕ) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let n := M p depth
    let last := Fin.last (physicalCount p depth+size p depth)
    ∃ C:State d n≃State d n,ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (Priced C ∧ Priced C.symm) ∧ (∃ Linv H:ℝ≥0, (∀x,‖fderiv ℝ (⇑C.symm) x‖≤(Linv:ℝ)) ∧ (∀x,‖fderiv ℝ (fderiv ℝ (⇑C)) x‖≤(H:ℝ))) ∧
      (∀x,peek last (C x)=peek last x) ∧ (∀x w,C (x+atom last w)=C x+atom last w) ∧
      (∀ g₁ g₂ x,let z := draw g₁ g₂ (pack p depth d x)
        (C x).1=rootReadout F g₁ g₂ 1 z ∧ (C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x) ∧
        ∀w:N p depth,(peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x)) =
          actualLocalReadout F g₁ g₂ w.val zeroGain z) ∧
      ∀ {ξ:ℝ} (_:0<ξ) (history:ℕ→ℝ×ℝ) (jstep time:ℕ) (g₁ g₂:ℝ)
        (ζ:Fin (paddedRows p (depth+1) (size p depth) g₁ g₂).length→ℝ) (_:∀i,0≤ζ i) (_:∀i,ζ i≤1),
        let hh := congrArg (·+1) (paddedRows_length p (depth+1) (size p depth) g₁ g₂)
        let μ := reindex hh (inputLaw F depth ξ history jstep (depth+1) (size p depth) time g₁ g₂ (paths p depth) ζ)
        HasMoment (μ.map C) ∧ ∃ f:State d n→ℝ,(μ.map C)=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ ∀y,0<f y := by
  intro p F n last
  obtain ⟨E,he,hi,⟨heP,hiP⟩,himp⟩ := VisitTerminalShearPrice.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode depth
  obtain ⟨hC,hI,hR,hS,hT⟩ := VisitTerminalFullArrayPack.actual E he hi
  obtain ⟨hF,hInv⟩ := parallel_priced (pack p depth d) (fill p depth d) (right_inv p depth d) E heP hiP
  obtain ⟨H,hH⟩ := hF.bound (hC.of_le (by norm_num))
  obtain ⟨L,M',hhInv⟩ := hInv
  refine ⟨native E,hC,hI,⟨hF,⟨L,M',hhInv⟩⟩,⟨L,H,fun x=>(hhInv.diff x).hasFDerivAt.le_of_lipschitz hhInv.lip,hH⟩,hS,hT,?_,?_⟩
  · intro g₁ g₂ x z
    obtain ⟨hY,_,hTr,hAll⟩ := himp g₁ g₂ z
    have hz : source g₁ g₂ z=pack p depth d x := realized g₁ g₂ _
    rw [hz,← hR] at hY hTr hAll
    exact ⟨hY,hTr,hAll⟩
  · intro ξ hξ hist jstep time g₁ g₂ ζ hζ0 hζ1 hh μ
    have hIn := VisitTerminalUnitTaggedDensity.actual F depth hξ hist jstep (depth+1) (size p depth) time
      (scheduled_row_inputs hA hK hdy hCut).1 g₁ g₂ (paths p depth) (paths_inj p depth) ζ hζ0 hζ1
    obtain ⟨f,_,h,hs,hpos,_⟩ := observed_density hh _ hIn (native E) hC hI
    have hM := VisitTerminalUnitMoment.actual F depth ξ hist jstep (depth+1) (size p depth) time g₁ g₂ (paths p depth) (paths_inj p depth) ζ
    have hr {d' n' m':ℕ} (e:n'=m') (ν:Measure (State d' n')) (hm:HasMoment ν) : HasMoment (reindex e ν) := by
      subst m'; exact hm
    obtain ⟨_,_,hPF⟩ := hF
    exact ⟨map_lipschitz hPF.lip (hr hh _ hM),_,h,hs,hpos⟩
end
end ColdStartV13.VisitTerminalPhysicalPrice
#print axioms ColdStartV13.VisitTerminalPhysicalPrice.actual
