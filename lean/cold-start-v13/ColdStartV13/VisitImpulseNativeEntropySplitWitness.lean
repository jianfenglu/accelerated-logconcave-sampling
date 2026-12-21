import ColdStartV13.VisitImpulseNativeStaticTreePack
import ColdStartV13.VisitImpulseNativeStaticRootPack
import ColdStartV13.VisitImpulseNativeStaticDefectSplit

namespace ColdStartV13.VisitImpulseNativeEntropySplitWitness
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
open scoped ENNReal NNReal
noncomputable section

/-- Original static impulse entropy. The verified local tree and
initial root packs are composed on the same unit-prior input, not
replayed as a larger geometry/search invocation. -/
theorem actual {d A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hU : ContDiff ℝ 1 U)
    (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : Space d) (hmode : ∀x,U x₀≤U x)
    (depth : ℕ) (hd : depth≤K) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ)
    (Pbase : Measure (Space d)) [IsProbabilityMeasure Pbase] :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let n := M p depth
    let nw := size p depth
    let H := depth+1
    let n₀ := (paddedRows p H nw g₁ g₂).length
    let ζ : Fin n₀→ℝ := fun _=>1
    let eqn : n₀+1=n :=
      congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
    let μ := reindex eqn (inputLaw F depth ξ history jstep H nw time g₁ g₂ (paths p depth) ζ)
    let P := phaseLaw F depth ξ history (jstep+1)
    let e₀ := spareCompletion (reduced (paddedCoeff p H nw g₁ g₂) ζ)
    let e := fun j : Fin n=>e₀ (j.cast eqn.symm)
    let b := (1/2:ℝ)*sampleLength (1/16) g₁ g₂
    let root := slot (p:=p) (h:=depth) none
    let Q := lift (d:=d) e
    let J := lift (d:=d) (basis root)
    let R := (heatLaw Pbase 1).prod (stdGaussian (ArraySpace n d))
    klDiv P ((heatLaw Pbase 1).prod (stdGaussian (Space d)))≠⊤ →
      ∃ chartLocal : State d n≃State d n, ∃ head : State d n≃ᵐState d n,
        ∃ tape : List (Step (State d n)), ∃ jRoot : State d n→ℝ,
        run tape=chartLocal ∧ valid R μ tape ∧
        (∀ z,(head z).1=z.1+(1/2:ℝ) • initialBlock F (z.1,J.adjoint z.2) ∧
          J.adjoint (head z).2=initialBlock F (z.1,J.adjoint z.2)) ∧
        (∀ (z : State d n) (w : N p depth),
          let v := draw g₁ g₂ (pack p depth d z)
          (peek (slot (some (.inl w))) (chartLocal z),peek (slot (some (.inr w))) (chartLocal z)) =
            actualLocalReadout F g₁ g₂ w.val zeroGain v) ∧
        (∀ z, jRoot z = VisitImpulseInitialBlockRN.defect F z.1 (J.adjoint z.2) +
          (logDensity Pbase 1 z.1-logDensity Pbase (1-(1/2:ℝ)^2)
            (z.1+(1/2:ℝ) • initialBlock F (z.1,J.adjoint z.2)))) ∧
        (∀ z,
          VisitImpulseEntropyChain.defect tape z=
            ((VisitImpulseRawDefectOrder.descending level).map fun w : N p depth=>
              let r := radius (Precision.q A K) w.val.2.1 (rayPath w.val)
              let hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
              let v := draw g₁ g₂ (pack p depth d z)
              VisitImpulsePhysicalFibreDefect.defect F (r:=r) hr.1 hr.2 1
                (centerRay F g₁ g₂ w.val v,(pack p depth d z).2 w)).sum) ∧
        (∀ (w : N p depth),
          Integrable (fun z : State d n=>
            let r := radius (Precision.q A K) w.val.2.1 (rayPath w.val)
            let hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
            let v := draw g₁ g₂ (pack p depth d z)
            VisitImpulsePhysicalFibreDefect.defect F (r:=r) hr.1 hr.2 1
              (centerRay F g₁ g₂ w.val v,(pack p depth d z).2 w)) μ) ∧
        Integrable jRoot μ ∧
        Measurable (fun z=>VisitImpulseEntropyChain.defect tape z+jRoot z) ∧
        (∀ z v,
          VisitImpulseEntropyChain.defect tape (z+atom (Fin.last (physicalCount p depth+nw)) v)+
            jRoot (z+atom (Fin.last (physicalCount p depth+nw)) v)=VisitImpulseEntropyChain.defect tape z+jRoot z) ∧
        let Φ := head ∘ chartLocal
        let read := fun z : State d n=>(z.1+b • Q.adjoint z.2-(1/2:ℝ) • J.adjoint z.2,Q.adjoint z.2)
        let law := (μ.map Φ).map read
        (klDiv law ((heatLaw Pbase (1-b^2)).prod (stdGaussian (Space d))))≠⊤ ∧
        (klDiv law ((heatLaw Pbase (1-b^2)).prod (stdGaussian (Space d)))).toReal -
          (klDiv P ((heatLaw Pbase 1).prod (stdGaussian (Space d)))).toReal ≤
          ∫ z,VisitImpulseEntropyChain.defect tape z+jRoot z ∂μ := by
  intro p F n nw H n₀ ζ eqn μ P e₀ e b root Q J R hH
  have hp := (scheduled_row_inputs hA hK hdy hCut).1
  have hζ₀ (i : Fin n₀) : 0≤ζ i := by norm_num [ζ]
  have hζ₁ (i : Fin n₀) : ζ i≤1 := by norm_num [ζ]
  let Y (w : Realization d) := taggedArray (actualMixedTags H time g₁ g₂ (paths p depth)) w
  let Y' : Realization d→ArraySpace n d := eqn ▸ Y
  obtain ⟨he₀,hroot,hs,hY,hμ₀⟩ := VisitImpulseActualSourceParameters.source (ξ:=ξ) F depth history jstep H nw time hp g₁ g₂
    (paths p depth) (paths_inj p depth) ζ hζ₀ hζ₁ rfl
  let i₀ : Fin (n₀+1) := (⟨0,by simp [n₀,paddedRows]⟩ : Fin n₀).castSucc
  have hri : i₀.cast eqn=root := Fin.ext rfl
  have hc := cast_coeff eqn e₀ i₀
  have he : ∑ i,e i^2=1 := hc.1.trans he₀
  have hej : e root=sampleLength (1/16) g₁ g₂ := by rw [←hri]; exact hc.2.trans hroot
  have hν : μ=liftInput P (baseMeasure d) Y' Q := by
    change reindex eqn (inputLaw F depth ξ history jstep H nw time g₁ g₂ (paths p depth) ζ)=_
    rw [hμ₀]
    exact cast_source eqn P (baseMeasure d) Y e₀
  let : IsProbabilityMeasure P := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let : IsProbabilityMeasure μ := VisitTerminalInputProbability.idx eqn _
    (VisitTerminalInputProbability.actual F depth ξ history jstep H nw time g₁ g₂ (paths p depth) ζ)
  have hMom : HasMoment μ := by
    have Hm {m n : ℕ} (eq : m=n) (ν : Measure (State d m)) (hm : HasMoment ν) :
        HasMoment (reindex eq ν) := by subst n; exact hm
    exact Hm eqn _ (VisitTerminalUnitMoment.actual F depth ξ history jstep H nw time g₁ g₂ (paths p depth) (paths_inj p depth) ζ)
  have hF (u : ℝ) (hu : 0<u) (_ : u≤1) : ContDiff ℝ 1 (F.force u) :=
    (scheduled (r:=1) hA hK hdy hCut hk one_pos le_rfl hU hSC hLip x₀ hmode).2.1 u hu
  have hsmall := root_small hA hK hdy hCut hk hU hSC hLip x₀ hmode
  have hJ := lift_isometry (d:=d) (basis root) (basis_unit root)
  obtain ⟨chartLocal,tape,hT,hRun,hFixed,hDef,hLocalI,hDM,hObs⟩ :=
    VisitImpulseNativeStaticTreePack.actual hA hK hdy hCut hk hU hSC hLip x₀ hmode
      depth hd g₁ g₂ Pbase μ hMom
  obtain ⟨head,hHead,hHeadRead,hHeadDef,hRI,hJM⟩ :=
    VisitImpulseNativeStaticRootPack.actual F hp hsmall hF Pbase J hJ μ hMom
  let jRoot := VisitImpulseNativeStaticRootPack.rootDefect F Pbase J
  have hJR (z : State d n) : jRoot (chartLocal z)=jRoot z := by
    unfold jRoot VisitImpulseNativeStaticRootPack.rootDefect
    rw [(hFixed z).1,(hFixed z).2]
  have hRIT : Integrable jRoot (μ.map (run tape)) := by
    apply (integrable_map_measure hJM.aestronglyMeasurable (run_measurable tape).aemeasurable).2
    refine hRI.congr (ae_of_all _ fun z=>?_)
    change jRoot z=jRoot (run tape z)
    rw [hRun,hJR]
  have hsrc := VisitImpulseEntropyEndpoint.fixed_length P Pbase (baseMeasure d) Y'
    (cast_measurable eqn Y (taggedArray_measurable _))
    (cast_standard eqn (baseMeasure d) Y hY) e root he
    (show (1/2:ℝ)∈Icc 0 1 by constructor <;> norm_num) hs hej hH
  dsimp only at hsrc
  rw [←hν] at hsrc
  obtain ⟨hfin,hbound⟩ := hsrc tape hT head hHead jRoot hHeadDef hRIT
  refine ⟨chartLocal,head,tape,jRoot,hRun,hT,hHeadRead,hObs,fun _=>rfl,hDef,hLocalI,
    hRI,hDM.add hJM,?_,?_⟩
  · intro z v
    let z' := z+atom (Fin.last (physicalCount p depth+nw)) v
    have hL : VisitImpulseEntropyChain.defect tape z'=VisitImpulseEntropyChain.defect tape z := by
      rw [hDef z',hDef z]
      apply congrArg List.sum
      apply List.map_congr_left
      intro w _
      exact VisitImpulseNativeStaticDefectSplit.local_spare F g₁ g₂ 1 w z v
    have hR' : jRoot z'=jRoot z :=
      VisitImpulseNativeStaticDefectSplit.root_spare (p:=p) (h:=depth)
        (fun k : Space d×Space d=>VisitImpulseInitialBlockRN.defect F k.1 k.2+
          (logDensity Pbase 1 k.1-logDensity Pbase (1-(1/2:ℝ)^2)
            (k.1+(1/2:ℝ) • initialBlock F k))) z v
    exact congrArg₂ (·+·) hL hR'
  · rw [hRun] at hfin hbound
    have hEq : (∫ z,VisitImpulseEntropyChain.defect tape z+jRoot (chartLocal z) ∂μ)=
        ∫ z,VisitImpulseEntropyChain.defect tape z+jRoot z ∂μ :=
      integral_congr_ae (ae_of_all _ fun z=>congrArg (VisitImpulseEntropyChain.defect tape z+·) (hJR z))
    exact ⟨hfin,hbound.trans_eq hEq⟩

end
end ColdStartV13.VisitImpulseNativeEntropySplitWitness
#print axioms ColdStartV13.VisitImpulseNativeEntropySplitWitness.actual
