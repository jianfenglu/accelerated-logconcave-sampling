import ColdStartV13.VisitTerminalActualWindowFourth
import ColdStartV13.VisitTerminalSameDensityTame
namespace ColdStartV13.VisitTerminalOriginalNativeOldPrice
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitStackPriceCalculus
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitTerminalAllVisitChart ColdStartV13.VisitContinuousReadoutGrowth
open ColdStartV13.VisitTerminalActualTreeShear ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalRealizeInput ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableBounds ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ExponentialSquareMoment ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitPostChartPhysicalRaw
open ColdStartV13.VisitPostChartEveryStep ColdStartV13.VisitPostChartManuscriptCost ColdStartV13.VisitPostChartGeometricCost
open ColdStartV13.VisitTerminalSharpShear ColdStartV13.VisitTerminalSharpTree ColdStartV13.VisitTerminalBlockPrice
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open scoped ENNReal NNReal ContDiff ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 1950000

/-- One single original β=1 terminal chart for both upper spare attenuation
and source regularity: the actual Y/tree actions, unchanged spare, square-
exponential moment, same positive analytic Haar density with Gaussian
envelopes, every polynomial jet ratio, and the exact numeric fourth. No
replacement of the chart or density witness when changing tasks. The
quantitative fourth proof is the strict OriginalPhaseDensityFourth proof;
the exact packed equivalence and original ambient inverse derivative
are exposed for the corrected-score geometry;
the original finite jets and unit moment expose the additional fields. -/
theorem actual : ∃ C₀:ℕ,∀{A B d:ℕ} {ε κ:ℝ} (_:16*(B+10)≤A) (hk:1≤κ)
    (_:κ≤Precision.size d ε ^ B)
    {U:Space d→ℝ} (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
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
      (∃ E : VisitTerminalAllNodeTape.B p depth d ≃ VisitTerminalAllNodeTape.B p depth d,
        C=native E ∧ LipschitzWith 8 E.symm) ∧
      ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (∀x,‖fderiv ℝ (⇑C.symm) x‖≤1+9*((n:ℝ)+1)) ∧
      (∀x,peek last (C x)=peek last x) ∧
      (∀x w,C (x+atom last w)=C x+atom last w) ∧
      (∀g₁ g₂ x,let z:=draw g₁ g₂ (pack p depth d x)
        (C x).1=rootReadout F g₁ g₂ 1 z ∧ (C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x) ∧
        ∀w:N p depth,(peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
          actualLocalReadout F g₁ g₂ w.val zeroGain z) ∧
      ∀(history:ℕ→ℝ×ℝ) (jstep time:ℕ) (g₁ g₂:ℝ)
        (ζ:Fin (paddedRows p (depth+1) (VisitTerminalAllLabels.size p depth) g₁ g₂).length→ℝ)
        (_:∀i,0≤ζ i) (_:∀i,ζ i≤1),
        let hh:=congrArg (·+1) (paddedRows_length p (depth+1) (VisitTerminalAllLabels.size p depth) g₁ g₂)
        let μ:=reindex hh (inputLaw F depth (Precision.ξ A K κ) history jstep (depth+1)
          (VisitTerminalAllLabels.size p depth) time g₁ g₂ (paths p depth) ζ)
        IsProbabilityMeasure (μ.map C) ∧ HasMoment (μ.map C) ∧
        ∃f,μ.map C=densityLaw (vol d n) f ∧ ContDiff ℝ ω f ∧ (∀z,0<f z) ∧ TameRatio f 1 ∧
          (∀k,∃D≥1,∀z,‖iteratedFDeriv ℝ k f z‖≤D*(1+‖z‖)^((k+1)*k)*f z) ∧
          fourth (μ.map C) f≤ENNReal.ofReal ((2:ℝ)^(L*C₀)):=by
  obtain ⟨C₀,hbudget⟩:=VisitPostChartManuscriptCost.quantitative 20
  refine ⟨C₀,?_⟩
  intro A B d ε κ hAB hk hm U hSC hU hLip x₀ hmode s K L depth p n last
  have hA:90≤A:=by omega
  have ha:A^2≤K:=(Precision.selected_fit A (Precision.size d ε)).1
  have hK:16≤K:=by nlinarith
  have hTy:K=2^s:=rfl
  have hd:depth≤K:=by dsimp [depth];omega
  let F:=posteriorFrame hA hK hTy ha hk hSC hU hLip x₀ hmode
  obtain ⟨E,he,hi,heP,hiP,himp⟩:=VisitTerminalSharpShear.actual hA hK hTy ha hk hSC hU hLip x₀ hmode depth hd
  obtain ⟨E',himp',hdens⟩:=VisitTerminalNativeAllDensityJets.actual hA hK hTy ha hk hSC hU hLip x₀ hmode depth hd
  have eq:E'=E:=by
    ext1 x
    let z:=draw 0 0 x
    have hz:source 0 0 z=x:=realized 0 0 x
    obtain ⟨hY,hB,_,hN⟩:=himp 0 0 z
    obtain ⟨hY',hT',hB',hN'⟩:=himp' 0 0 z
    rw [hz] at hY hB hN hY' hT' hB' hN'
    exact Prod.ext (Prod.ext (hY'.trans hY.symm) (hB'.trans hB.symm)) (funext (fun w=>(hN' w).trans (hN w).symm))
  rw [eq] at hdens
  obtain ⟨hC,hI,hR,hS,hT⟩:=VisitTerminalFullArrayPack.actual E he hi
  obtain ⟨hF,hInv⟩:=VisitTerminalAmbientPrice.ambient E heP hiP
  let C:=native E
  have bank:=VisitTerminalAllNodeFiniteJets.same_bank hA hK hTy ha hk hSC hU hLip x₀ hmode depth 2 E
    (fun a b z=>⟨(himp a b z).2.2.1,(himp a b z).2.1,(himp a b z).2.2.2⟩)
  have jets:=VisitTerminalNativeAllDensityJets.ambient E bank.1 bank.2
  let l:=1+9*((n:ℝ)+1)
  let Q:=((n:ℝ)+1)*(cap A K hK:ℝ)
  have hD(x:State d n):‖fderiv ℝ (⇑C.symm) x‖≤l:=(hI.differentiable (by norm_num) x).hasFDerivAt.le_of_lipschitz hInv
  have hH(x:State d n):‖fderiv ℝ (fderiv ℝ (⇑C)) x‖≤Q:=
    ((hC.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt.le_of_lipschitz hF.dlip
  have hξ:0<Precision.ξ A K κ:=(VisitPostChartClockRank.parameters hAB (zero_le_one.trans hk) hm).2.1
  have geom:=VisitPostChartGeometricCost.physical hA hK hTy ha
  have qcap:Q≤((2:ℝ)^L)^20:=by
    change ((n:ℝ)+1)*(cap A K hK:ℝ)≤_
    simpa only [cap,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] using geom.2
  have hpCap:=hbudget hAB (zero_le_one.trans hk) hm (by dsimp [l];positivity : 0≤l)
    geom.1 (by dsimp [Q];positivity : 0≤Q) qcap
  refine ⟨C,F,⟨hA,hK,ha,rfl⟩,⟨E,rfl,hiP⟩,hC,hI,hD,hS,hT,?_,?_⟩
  · intro g₁ g₂ x z
    obtain ⟨hY,_,hB,hN⟩:=himp g₁ g₂ z
    have hz:source g₁ g₂ z=pack p depth d x:=realized g₁ g₂ _
    rw [hz,←hR] at hY hB hN
    exact ⟨hY,hB,hN⟩
  · intro hist j tm g₁ g₂ ζ h0 h1 hh μ
    let P:=inputLaw F depth (Precision.ξ A K κ) hist j (depth+1)
      (VisitTerminalAllLabels.size p depth) tm g₁ g₂ (paths p depth) ζ
    let : IsProbabilityMeasure P:=VisitTerminalInputProbability.actual F depth _ hist j (depth+1)
      (VisitTerminalAllLabels.size p depth) tm g₁ g₂ (paths p depth) ζ
    let : IsProbabilityMeasure μ:=VisitTerminalInputProbability.idx hh P inferInstance
    let : IsProbabilityMeasure (μ.map C):=(Measure.isProbabilityMeasure_map_iff hC.continuous.measurable.aemeasurable).2 inferInstance
    obtain ⟨f,hf,hf₀,hfa,hfRat⟩:=hdens hξ hist j tm g₁ g₂ ζ h0 h1
    obtain ⟨u,hu,hCu,hu₀,hCap⟩:=VisitTerminalActualWindowFourth.old_raw F depth hξ hist j (depth+1)
      (VisitTerminalAllLabels.size p depth) tm (scheduled_row_inputs hA hK hTy ha).1
      g₁ g₂ (paths p depth) (paths_inj p depth) ζ h0 h1
    have hhCap:fourth P u≤ENNReal.ofReal (rawCap d n (Precision.ξ A K κ)):=
      hCap.trans_eq (congrArg (fun j:ℕ=>ENNReal.ofReal (rawCap d j (Precision.ξ A K κ))) hh)
    obtain ⟨g,hg,hCg,hg₀,hgCap⟩:=VisitPostChartNative.reindexed hh P ⟨u,hu,hCu,hu₀,hhCap⟩ C hC hI
      (by dsimp [l];positivity) (by dsimp [Q];positivity) (fun x=>hD (C x)) hH
    let : (vol d n).IsAddHaarMeasure := by unfold vol;infer_instance
    have fg:=VisitTerminalSameDensityTame.same (vol d n) f g hfa.continuous hCg.continuous
      (fun z=>(hf₀ z).le) (fun z=>(hg₀ z).le) (hf.symm.trans hg)
    have hM:=VisitTerminalUnitMoment.actual F depth (Precision.ξ A K κ) hist j (depth+1)
      (VisitTerminalAllLabels.size p depth) tm g₁ g₂ (paths p depth) (paths_inj p depth) ζ
    have reindexed_moment {d' n' m':ℕ} (e:n'=m') (u:Measure (State d' n'))
        (h:HasMoment u):HasMoment (reindex e u):=by subst m';exact h
    have hCM:HasMoment (μ.map C):=map_lipschitz hF.lip (reindexed_moment hh P hM)
    have tame:=VisitTerminalSameDensityTame.actual F depth hξ hist j (depth+1)
      (VisitTerminalAllLabels.size p depth) tm (scheduled_row_inputs hA hK hTy ha).1 g₁ g₂ (paths p depth)
      (paths_inj p depth) ζ h0 h1 hh C jets.1 jets.2 f hfa hf₀ hf
    exact ⟨inferInstance,hCM,f,hf,hfa,hf₀,tame,hfRat,fg.symm ▸ (hgCap.trans hpCap)⟩
end
end ColdStartV13.VisitTerminalOriginalNativeOldPrice
#print axioms ColdStartV13.VisitTerminalOriginalNativeOldPrice.actual
