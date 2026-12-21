import ColdStartV13.VisitPostChartManuscript
import ColdStartV13.VisitTerminalPhysicalDerivative
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
namespace ColdStartV13.VisitTerminalActualWindowFourth
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitRawFullDensity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalUnitSource
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitPostChartFourthTransport
open ColdStartV13.VisitPostChartActualPhaseFourth ColdStartV13.VisitActualSourceScoreFourth
open ColdStartV13.KineticSourcePhaseClock ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitRefreshedJointDensity
open ColdStartV13.VisitPostChartTaggedFourth ColdStartV13.VisitPostChartPhysicalRaw
open ColdStartV13.VisitPostChartObservedPhase ColdStartV13.VisitPostChartWhitening
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1100000

theorem old_raw {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ}
    (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hi : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) :
    let n := (paddedRows grid H nw g₁ g₂).length+1
    let μ := inputLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ
    ∃ f : State d n→ℝ, μ=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ (∀x,0<f x) ∧
      fourth μ f≤ENNReal.ofReal (rawCap d n ξ) := by
  intro n μ
  let ν := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure ν := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let tags := actualMixedTags H time g₁ g₂ paths
  let Q := lift (d:=d) (spareCompletion η)
  have h1 : momentumObservedLaw ν 1 (Real.sqrt (1-(1:ℝ)^2))=ν := by
    rw [show Real.sqrt (1-(1:ℝ)^2)=0 by norm_num,momentumObservedLaw]
    have eq : observeMomentum (E:=Space d) 1 0=Prod.fst := by funext z; simp [observeMomentum]
    rw [eq,measurePreserving_fst.map_eq]
  obtain ⟨f,hC,hp,hJ,hM⟩ := VisitPostChartObservedPhase.actual F depth hξ history jstep (β:=1) zero_le_one le_rfl
  rw [h1] at hJ hM
  have hs := taggedArray_standard (d:=d) tags (actualMixedTags_injective H time g₁ g₂ paths hi)
  have hQ := reduced_complement_complete (d:=d) _ _ (paddedCoeff_mass _ _ _ hg _ _) hζ₀ hζ₁
  obtain ⟨hr,hd,hpos,hF⟩ := VisitPostChartRawFourth.mem ν (baseMeasure d) (taggedArray tags) (taggedArray_measurable tags) hs Q hQ _ hp hC hJ
  refine ⟨_,hr,hd,hpos,hF.trans ?_⟩
  have hZ := gaussian n d
  have hsc : 0≤phaseCap d ξ := mul_nonneg (pow_nonneg (cap_pos hξ) _) (mul_nonneg (by positivity) scalarGaussianFourth_nonneg)
  have hc : 0 ≤ scalarGaussianFourth := integral_nonneg fun _=>by positivity
  unfold rawCap
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16),ENNReal.ofReal_add hsc (mul_nonneg (sq_nonneg _) hc),ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (add_le_add hM hZ) _
end
end ColdStartV13.VisitTerminalActualWindowFourth
#print axioms ColdStartV13.VisitTerminalActualWindowFourth.old_raw
namespace ColdStartV13.VisitTerminalActualWindowFourth
open Set MeasureTheory ProbabilityTheory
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
open scoped ENNReal Gradient ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 1100000
open ColdStartV13.VisitPostChartEveryStep ColdStartV13.VisitPostChartManuscriptCost ColdStartV13.VisitPostChartGeometricCost
open ColdStartV13.VisitTerminalSharpShear ColdStartV13.VisitTerminalSharpTree ColdStartV13.VisitTerminalBlockPrice
/-- The true old absolute position score is projected on the same two independent Gaussians and physical noisy row. Its fourth is numeric for every fixed h,v and the original full-tree draw, without any per-N bound. -/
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
        (ζ:Fin (paddedRows p (depth+1) (VisitTerminalAllLabels.size p depth) g₁ g₂).length→ℝ) (_:∀i,0≤ζ i) (_:∀i,ζ i≤1),
        let hh:=congrArg (·+1) (paddedRows_length p (depth+1) (VisitTerminalAllLabels.size p depth) g₁ g₂)
        let μ:=reindex hh (inputLaw F depth (Precision.ξ A K κ) history jstep (depth+1) (VisitTerminalAllLabels.size p depth) time g₁ g₂ (paths p depth) ζ)
        ∃g,μ.map C=densityLaw (vol d n) g ∧ ContDiff ℝ 2 g ∧ (∀z,0<g z) ∧
          let old:=fun z:State d n=>gradient (fun y=>Real.log (g (y,z.2))) z.1
          let ν:=((μ.map C).prod (stdGaussian (Space d))).prod (stdGaussian (Space d))
          ∀T:((State d n×Space d)×Space d)→((Space d×Space d)×Space d), Measurable T →
            Integrable (fun z=>‖ν[fun z=>old z.1.1 | MeasurableSpace.comap T inferInstance] z‖^4) ν ∧
            (∫z,‖ν[fun z=>old z.1.1 | MeasurableSpace.comap T inferInstance] z‖^4 ∂ν)≤(2:ℝ)^(L*C₀) := by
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
  intro hist j tm g₁ g₂ ζ h0 h1 hh μ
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
  let P:=inputLaw F depth (Precision.ξ A K κ) hist j (depth+1) (VisitTerminalAllLabels.size p depth) tm g₁ g₂ (paths p depth) ζ
  let : IsProbabilityMeasure P:=VisitTerminalInputProbability.actual F depth (Precision.ξ A K κ) hist j (depth+1) (VisitTerminalAllLabels.size p depth) tm g₁ g₂ (paths p depth) ζ
  let : IsProbabilityMeasure μ:=VisitTerminalInputProbability.idx hh P inferInstance
  let : IsProbabilityMeasure (μ.map C):=(Measure.isProbabilityMeasure_map_iff hC.continuous.measurable.aemeasurable).2 inferInstance
  obtain ⟨f,hP,hf,hplus,hcap⟩:=old_raw F depth hξ hist j (depth+1) (VisitTerminalAllLabels.size p depth) tm (scheduled_row_inputs hA hK hTy hc).1 g₁ g₂ (paths p depth) (paths_inj p depth) ζ h0 h1
  have hp : fourth P f≤ENNReal.ofReal (rawCap d n (Precision.ξ A K κ)):=hcap.trans_eq (congrArg (fun k:ℕ=>ENNReal.ofReal (rawCap d k (Precision.ξ A K κ))) hh)
  obtain ⟨g,hμ,hreg,hpos,h4⟩:=VisitPostChartNative.reindexed hh P ⟨f,hP,hf,hplus,hp⟩ C hC hI hl hhs (fun x=>hD (C x)) hH
  refine ⟨g,hμ,hreg,hpos,?_⟩
  intro old ν T _mT
  have base:=VisitPostChartSpatialLaw.real_bound (μ.map C) g hreg hpos (fun _ _=>0) (fun _=>differentiable_const _) (fun _=>0) (fun _=>0) (h4.trans hcost) (by positivity)
  simp only [add_zero,sub_zero,gradient_fun_const] at base
  have cont : Continuous old := by
    let k:=ContinuousLinearMap.inl ℝ (Space d) (ArraySpace n d)
    have eq(z:State d n):old z=(toDual ℝ (Space d)).symm ((absScore g z).comp k):=by
      simpa only [add_zero,sub_zero,gradient_fun_const] using VisitPostChartSpatialLaw.identity g (hreg.differentiable (by norm_num)) hpos (fun _=>0) (differentiable_const _) z 0 0
    rw [funext eq]
    exact (toDual ℝ (Space d)).symm.continuous.comp (Continuous.clm_comp ((hreg.log (fun z=>(hpos z).ne')).continuous_fderiv (by norm_num)) continuous_const)
  have im: MemLp old 4 (μ.map C):=VisitTerminalRowMarkMoments.four cont.aestronglyMeasurable base.1
  have iM:MemLp (fun z:(State d n×Space d)×Space d=>old z.1.1) 4 ν:=(im.comp_fst _).comp_fst _
  have hi:=iM.integrable_norm_pow (p:=4) (by norm_num)
  have con:= (iM.condExp (m:=MeasurableSpace.comap T inferInstance) (by norm_num)).integrable_norm_pow (p:=4) (by norm_num)
  refine ⟨con,?_⟩
  have H: (∫z,‖ν[fun z=>old z.1.1 | MeasurableSpace.comap T inferInstance] z‖^4 ∂ν)≤∫z,‖old z.1.1‖^4 ∂ν:=by
    have hh' : Integrable (fun z:(State d n×Space d)×Space d=>‖old z.1.1‖^((4:ℕ):ℝ)) ν:=by simpa only [Real.rpow_natCast] using hi
    simpa only [Real.rpow_natCast] using integral_norm_condExp_rpow_le (m:=MeasurableSpace.comap T inferInstance) (p:=((4:ℕ):ℝ)) (by norm_num) hh'
  refine H.trans (le_trans (le_of_eq ?_) base.2)
  let γ:=stdGaussian (Space d)
  calc
    _ = ∫z:State d n×Space d,‖old z.1‖^4 ∂(μ.map C).prod γ := by
      simpa using integral_fun_fst (μ:=(μ.map C).prod γ) (ν:=γ) (fun z:State d n×Space d=>‖old z.1‖^4)
    _ = ∫z:State d n,‖old z‖^4 ∂μ.map C := by
      simpa using integral_fun_fst (μ:=μ.map C) (ν:=γ) (fun z:State d n=>‖old z‖^4)
end
end ColdStartV13.VisitTerminalActualWindowFourth
#print axioms ColdStartV13.VisitTerminalActualWindowFourth.absolute
