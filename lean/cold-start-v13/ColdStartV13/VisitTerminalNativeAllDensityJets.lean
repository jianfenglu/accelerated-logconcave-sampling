import ColdStartV13.VisitTerminalAllNodeFiniteJets
import ColdStartV13.VisitStackNativeDensityRatios
namespace ColdStartV13.VisitTerminalNativeAllDensityJets
open Real Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalAllNodeFiniteJets ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitStackPolynomialLogTransport ColdStartV13.VisitStackNativeDensityRatios
open ColdStartV13.VisitStackJacobianEnvelope ColdStartV13.RelativeDeBruijn
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GainActualForwardClock ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitTerminalAllVisitChart ColdStartV13.VisitStackPriceCalculus
open ColdStartV13.VisitFreshRootHigher
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitNativeTraceRead
open scoped ContDiff NNReal
noncomputable section
set_option maxHeartbeats 1100000

theorem ambient {p h d k:ℕ}(E:B p h d≃B p h d)(he:FiniteJet k E)(hi:FiniteJet k E.symm):
    FiniteJet k (native E) ∧ FiniteJet k (native E).symm:=by
  let P:=pack p h d
  let I:=fill p h d
  let N:=-(ContinuousLinearMap.id ℝ (B p h d))
  let D:=ContinuousLinearMap.id ℝ (State d (M p h))
  have hneg:FiniteJet k (fun x=> -(P x)):=chain (f:=P) (g:=N) (clm k P) (clm k N)
  have body (e:B p h d→B p h d)(hg:FiniteJet k e):FiniteJet k (fun x=>x+I (e (P x)-P x)):=by
    let u:=e ∘ P
    let v:=fun x=> -(P x)
    have hs:=plus (f:=u) (g:=v) (chain (f:=P) (g:=e) (clm k P) hg) hneg
    have hb:=plus (f:=D) (g:=I ∘ (u+v)) (clm k D) (chain (f:=u+v) (g:=I) hs (clm k I))
    change FiniteJet k (fun x=>x+I (e (P x)+ -(P x))) at hb
    simpa only [sub_eq_add_neg] using hb
  exact ⟨body E he,body E.symm hi⟩

theorem idx {d n m:ℕ}(e:n=m)(μ:Measure (State d n))
    (h:∃g:State d n→ℝ, μ=densityLaw (vol d n) (fun x=>exp (g x)) ∧
       ContDiff ℝ ω g ∧ ∀k,PolyJets g k (k+1)):
    ∃g:State d m→ℝ, reindex e μ=densityLaw (vol d m) (fun x=>exp (g x)) ∧
      ContDiff ℝ ω g ∧ ∀k,PolyJets g k (k+1):=by
  subst m;exact h

/-- A single positive analytic Haar density (not a different version for each k) for
the original β=1 tagged history after every local Φ₁⁰ and the last Y impulse.
The exact same observed rows retain the original chart's lower, upper, and finite
order statements. Polynomial constants may depend on the original history. -/
theorem actual {d A K s:ℕ}{κ:ℝ}(hA:90≤A)(hK:16≤K)(hdy:K=2^s)(hCut:A^2≤K)
    {U:Space d→ℝ}(hk:1≤κ)(hsc:StrongConvexOn univ κ⁻¹ U)(hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)(x₀:Space d)(hm:∀x,U x₀≤U x)(depth:ℕ)(hd:depth≤K):
    let p:=s*A
    let F:=posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hm
    let n:=M p depth
    let hp:=(scheduled_row_inputs hA hK hdy hCut).1
    ∃E:B p depth d≃B p depth d,
      (∀g₁ g₂ (z:Input p (depth+1) d),let y:=E (source g₁ g₂ z)
        y.1.1=rootReadout F g₁ g₂ 1 z ∧ y.1.1=z.1.1+(1/2:ℝ) • y.1.2 ∧
        y.1.2=comparisonZ g₁ g₂ z-∑i,VisitRootMomentumInverse.primitiveWeight p hp 1 i • F.force (rootRadius p i) (F.rootSolve z.1.1 (comparisonZ g₁ g₂ z) i) ∧
        ∀w:N p depth,y.2 w=actualLocalReadout F g₁ g₂ w.val zeroGain z) ∧
      ∀{ξ:ℝ} (_:0<ξ)(hist:ℕ→ℝ×ℝ)(j time:ℕ)(g₁ g₂:ℝ)(ζ:Fin (paddedRows p (depth+1) (size p depth) g₁ g₂).length→ℝ)
        (_:∀i,0≤ζ i)(_:∀i,ζ i≤1),
        let hh:=congrArg (·+1) (paddedRows_length p (depth+1) (size p depth) g₁ g₂)
        let μ:=reindex hh (inputLaw F depth ξ hist j (depth+1) (size p depth) time g₁ g₂ (paths p depth) ζ)
        ∃f:State d n→ℝ, μ.map (native E)=densityLaw (vol d n) f ∧ (∀z,0<f z) ∧
          ContDiff ℝ ω f ∧ ∀k,∃C≥1,∀z,‖iteratedFDeriv ℝ k f z‖≤C*(1+‖z‖)^((k+1)*k)*f z:=by
  intro p F n hp
  obtain ⟨E,he,hi,hF,hI,hread⟩:=VisitTerminalSharpShear.actual hA hK hdy hCut hk hsc hU hLip x₀ hm depth hd
  have bank (k:ℕ):=same_bank hA hK hdy hCut hk hsc hU hLip x₀ hm depth k E (fun a b z=>⟨(hread a b z).2.2.1,(hread a b z).2.1,(hread a b z).2.2.2⟩)
  have hC (k:ℕ):=ambient E (bank k).1 (bank k).2
  have hω:ContDiff ℝ ω (native E):=(hC 0).1.1
  have hiω:ContDiff ℝ ω (native E).symm:=(hC 0).2.1
  obtain ⟨hcap,hinv⟩:=VisitTerminalAmbientPrice.ambient E hF hI
  obtain ⟨_,l,_,_,hl,_,_,hj,_⟩:=inverse_absdet_bounds (native E)
    (hω.of_le (by simp)) (hiω.of_le (by simp)) hcap.lip hinv
  refine ⟨E,(fun a b z=>⟨(hread a b z).1,(hread a b z).2.2.1,(hread a b z).2.1,(hread a b z).2.2.2⟩),?_⟩
  intro ξ hξ hist j time a b ζ hζ hζ' hh μ
  obtain ⟨g,hm,ha,hg⟩:=idx hh _ (VisitTerminalTaggedInputLogJets.actual F depth hξ hist j (depth+1) (size p depth) time hp a b (paths p depth) (paths_inj p depth) ζ hζ hζ')
  let C:=native E
  let f:=fun z:State d n=>|(fderiv ℝ C.symm z).det| * exp (g (C.symm z))
  let : (vol d n).IsAddHaarMeasure := by unfold vol; infer_instance
  have HH (k:ℕ):=actual_density (vol d n) g ha C hω hiω (hg k) (hC (k+1)).1.2 (hC (k+1)).2.2
  refine ⟨f,?_,fun z=>mul_pos (hl.trans_le (hj z).1) (exp_pos _),(HH 0).2.1,fun k=>(HH k).2.2⟩
  change (reindex hh _).map _=_;rw [hm]
  exact (HH 0).1
end
end ColdStartV13.VisitTerminalNativeAllDensityJets
#print axioms ColdStartV13.VisitTerminalNativeAllDensityJets.actual
