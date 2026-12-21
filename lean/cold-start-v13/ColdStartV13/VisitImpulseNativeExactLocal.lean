import ColdStartV13.VisitImpulseNativeStaticTreePack

namespace ColdStartV13.VisitImpulseNativeExactLocal
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTerminalAllVisitChart ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitTerminalUnitMoment
open ColdStartV13.VisitTerminalInputProbability ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitImpulseActualSourceParameters ColdStartV13.VisitImpulseSourceEntropy
open ColdStartV13.VisitImpulseEntropyChain ColdStartV13.VisitImpulseReferenceRead
open ColdStartV13.VisitImpulseScheduledFibrePrice ColdStartV13.VisitImpulsePhysicalFibreDefect
open ColdStartV13.ExponentialSquareMoment ColdStartV13.FisherHeatPointwise
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.GibbsCurvature
open ColdStartV13.InitialBlockCoordinates ColdStartV13.LocalZeroGainBlock
open ColdStartV13.VisitImpulseNativeCompactDefectRead
open scoped ENNReal NNReal
noncomputable section

def core {d p h : ℕ} {q L : ℝ} (F : Frame p q L (Space d))
    (g₁ g₂ : ℝ) (z : B p h d) : B p h d :=
  (z.1,fun w=>actualLocalReadout F g₁ g₂ w.val zeroGain (draw g₁ g₂ z))

def formula {d p h : ℕ} {q L : ℝ} (F : Frame p q L (Space d))
    (g₁ g₂ : ℝ) (z : State d (M p h)) : State d (M p h) :=
  z+fill p h d (core F g₁ g₂ (pack p h d z)-pack p h d z)

/-- Recover the explicit unchanged-complement local tape from the
already-proved native row-by-row RN plan and actual all-node renderer. -/
theorem actual {d A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hU : ContDiff ℝ 1 U)
    (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : Space d) (hmode : ∀x,U x₀≤U x)
    (depth : ℕ) (hd : depth≤K) (g₁ g₂ : ℝ)
    (Pbase : Measure (Space d)) [IsProbabilityMeasure Pbase]
    (μ : Measure (State d (M (s*A) depth))) [IsProbabilityMeasure μ] (hMom : HasMoment μ) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let n := M p depth
    let R := (heatLaw Pbase 1).prod (stdGaussian (ArraySpace n d))
    ∃ tape : List (Step (State d n)), valid R μ tape ∧
      run tape=formula F g₁ g₂ ∧
      (∀ z,VisitImpulseEntropyChain.defect tape z=
        ((VisitImpulseRawDefectOrder.descending level).map fun w : N p depth=>
          rawDefect F g₁ g₂ 1 w z).sum) := by
  intro p F n R
  obtain ⟨center,f,hC,hErase,_hf,_hfi,hPhi,hcenter,hObs⟩ :=
    VisitImpulseActualAllBank.actual hA hK hdy hCut hk hU hSC hLip x₀ hmode depth hd
  let rad := fun w : N p depth=>radius (Precision.q A K) w.val.2.1 (rayPath w.val)
  let hb := fun w : N p depth=>radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
  let k := VisitTerminalBlockPrice.D A K hK
  have hSch (r : ℝ) (hr : 0<r) (hr₁ : r≤1) :=
    scheduled (r:=r) hA hK hdy hCut hk hr hr₁ hU hSC hLip x₀ hmode
  have hF (v : ℝ) (hv : 0<v) (_ : v≤1) : ContDiff ℝ 1 (F.force v) :=
    (hSch 1 one_pos le_rfl).2.1 v hv
  have hSmall : k<1 := (hSch 1 one_pos le_rfl).1
  have hLp (w : N p depth) : LipschitzWith k (correction F (hb w).1 (hb w).2 1) :=
    (hSch (rad w) (hb w).1 (hb w).2).2.2 1 (by constructor <;> norm_num)
  let : IsProbabilityMeasure (heatLaw Pbase 1) := isProbabilityMeasure_heatLaw Pbase 1
  obtain ⟨tape,hT,hRun,hDef⟩ := VisitImpulseTreeRNPlan.actual F rad (fun w=>(hb w).1)
    (fun w=>(hb w).2) hF center (fun w=>⟨_,(hC w).2⟩) hErase f hPhi hSmall hLp (heatLaw Pbase 1) μ hMom
  have he (z : B p depth d) : full level center f depth z=core F g₁ g₂ z := by
    refine Prod.ext (unchanged level center f depth z) ?_
    funext w
    let v := draw g₁ g₂ z
    have hz : source g₁ g₂ v=z := realized g₁ g₂ z
    have hh := hObs g₁ g₂ v w
    rw [hz] at hh
    exact hh
  refine ⟨tape,hT,?_,?_⟩
  · rw [hRun]
    funext z
    change z+fill p depth d (full level center f depth (pack p depth d z)-pack p depth d z)=_
    exact congrArg (fun b=>z+fill p depth d (b-pack p depth d z)) (he (pack p depth d z))
  · intro z
    rw [hDef z]
    apply congrArg List.sum
    apply List.map_congr_left
    intro w _
    let v := draw g₁ g₂ (pack p depth d z)
    have hz : source g₁ g₂ v=pack p depth d z := realized g₁ g₂ _
    have hh := hcenter w g₁ g₂ v
    rw [hz] at hh
    change VisitImpulsePhysicalFibreDefect.defect F (hb w).1 (hb w).2 1
      (center w (earlier level (level w) (pack p depth d z)),(pack p depth d z).2 w)=_
    exact congrArg (fun c=>VisitImpulsePhysicalFibreDefect.defect F (hb w).1 (hb w).2 1
      (c,(pack p depth d z).2 w)) hh

end
end ColdStartV13.VisitImpulseNativeExactLocal
#print axioms ColdStartV13.VisitImpulseNativeExactLocal.actual
