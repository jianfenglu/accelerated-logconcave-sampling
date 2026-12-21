import ColdStartV13.VisitImpulseActualStaticConsumer
import ColdStartV13.VisitImpulseNativeCompactDefectRead

namespace ColdStartV13.VisitImpulseNativeStaticTreePack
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

/-- Actual local zero-gain triangular entropy tape, separately from
the terminal root and choice of raw prior. The true compact source
moment is used only by the original signed raw log L¹. -/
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
    let root := slot (p:=p) (h:=depth) none
    let J := lift (d:=d) (basis root)
    let R := (heatLaw Pbase 1).prod (stdGaussian (ArraySpace n d))
    ∃ chartLocal : State d n≃State d n, ∃ tape : List (Step (State d n)),
      valid R μ tape ∧ run tape=chartLocal ∧
      (∀ z,(chartLocal z).1=z.1 ∧ J.adjoint (chartLocal z).2=J.adjoint z.2) ∧
      (∀ z,(VisitImpulseEntropyChain.defect tape z)=
        ((VisitImpulseRawDefectOrder.descending level).map fun w : N p depth=>
          rawDefect F g₁ g₂ 1 w z).sum) ∧
      (∀ w : N p depth,Integrable (rawDefect F g₁ g₂ 1 w) μ) ∧
      Measurable (VisitImpulseEntropyChain.defect tape) ∧
      (∀ (z : State d n) (w : N p depth),
        let v := draw g₁ g₂ (pack p depth d z)
        (peek (slot (some (.inl w))) (chartLocal z),peek (slot (some (.inr w))) (chartLocal z)) =
          actualLocalReadout F g₁ g₂ w.val zeroGain v) := by
  intro p F n root J R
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
  let Z (w : N p depth) (z : State d n) :=
    (center w (earlier level (level w) (pack p depth d z)),(pack p depth d z).2 w)
  let localJ (w : N p depth) (z : State d n) :=
    VisitImpulsePhysicalFibreDefect.defect F (hb w).1 (hb w).2 1 (Z w z)
  have hLocalL (w : N p depth) : ∃ k : ℝ≥0,LipschitzWith k (Z w) := by
    let Rw := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : N p depth=>Space d×Space d) w).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (pack p depth d))
    have he : Z w = fun z=>(center w (pack p depth d z),Rw z) := by
      funext z
      unfold Z
      rw [hErase]
      rfl
    rw [he]
    exact ⟨_,((hC w).2.comp (pack p depth d).lipschitzWith).prodMk Rw.lipschitzWith⟩
  have hLocalM (w : N p depth) : Measurable (localJ w) := by
    obtain ⟨_,h⟩ := hLocalL w
    exact (defect_measurable F (hb w).1 (hb w).2 1 hF).comp h.continuous.measurable
  have hLocalI (w : N p depth) : Integrable (localJ w) μ := by
    obtain ⟨_,hL⟩ := hLocalL w
    obtain ⟨M,hM,hGrow⟩ := VisitImpulseRootRawIntegrable.growth_lip (Z w) hL
    exact VisitImpulseRawLogIntegrable.local_raw hMom F (hb w).1 (hb w).2 1
      (hLp w) hSmall hF (Z w) hL.continuous.measurable hM hGrow
  have hRender (w : N p depth) (z : State d n) :
      (Z w z).1=centerRay F g₁ g₂ w.val (draw g₁ g₂ (pack p depth d z)) := by
    let v := draw g₁ g₂ (pack p depth d z)
    have hz : source g₁ g₂ v=pack p depth d z := realized g₁ g₂ _
    have hu := hcenter w g₁ g₂ v
    rwa [hz] at hu
  have hSumM (l : List (N p depth)) : Measurable (fun z=> (l.map fun w=>localJ w z).sum) := by
    induction l with
    | nil => exact measurable_const
    | cons w tail ih => exact (hLocalM w).add ih
  have hDefM : Measurable (VisitImpulseEntropyChain.defect tape) := by
    rw [show VisitImpulseEntropyChain.defect tape =
      (fun z=>((VisitImpulseRawDefectOrder.descending level).map fun w=>localJ w z).sum) from
        funext hDef]
    exact hSumM _
  let chartLocal := native (full level center f depth)
  have hRootRead (z : State d n) : J.adjoint z.2=peek root z := by
    change (lift (d:=d) (basis root)).adjoint z.2=readBlock root z.2
    ext a
    rw [basis_adjoint,readBlock_apply]
  have hFixed (z : State d n) : (chartLocal z).1=z.1 ∧ J.adjoint (chartLocal z).2=J.adjoint z.2 := by
    have hl : pack p depth d (chartLocal z)=full level center f depth (pack p depth d z) :=
      VisitTraceExtension.read_replace _ _ (right_inv p depth d) _ _
    have he := congrArg Prod.fst hl
    rw [unchanged level center f depth] at he
    refine ⟨?_,?_⟩
    · exact congrArg (fun v : Space d×Space d=>v.1) he
    · rw [hRootRead,hRootRead]
      exact congrArg (fun v : Space d×Space d=>v.2) he
  have hLocalEq (w : N p depth) (z : State d n) :
      localJ w z=rawDefect F g₁ g₂ 1 w z := by
    change VisitImpulsePhysicalFibreDefect.defect F (hb w).1 (hb w).2 1
      ((Z w z).1,(pack p depth d z).2 w)=_
    rw [hRender]
    rfl
  refine ⟨chartLocal,tape,hT,hRun,hFixed,?_,?_,hDefM,?_⟩
  · intro z
    rw [hDef z]
    apply congrArg List.sum
    apply List.map_congr_left
    intro w _
    exact hLocalEq w z
  · intro w
    exact (hLocalI w).congr (ae_of_all _ (hLocalEq w))
  · intro z w
    let v := draw g₁ g₂ (pack p depth d z)
    have hz : source g₁ g₂ v=pack p depth d z := realized g₁ g₂ _
    have hl : pack p depth d (chartLocal z)=full level center f depth (pack p depth d z) :=
      VisitTraceExtension.read_replace _ _ (right_inv p depth d) _ _
    have ho := hObs g₁ g₂ v w
    rw [hz,←hl] at ho
    exact ho

end
end ColdStartV13.VisitImpulseNativeStaticTreePack
#print axioms ColdStartV13.VisitImpulseNativeStaticTreePack.actual
