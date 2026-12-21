import ColdStartV13.VisitImpulseNativeEntropySplitWitness
import ColdStartV13.VisitImpulseNativeExactHeadShape
import ColdStartV13.VisitImpulseNativeExactLocalReads

namespace ColdStartV13.VisitImpulseNativeExactProjection
open ColdStartV13.VisitImpulseNativeCompactDefectRead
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

/-- The static KL bound with no chart witness in its result:
the law is exactly the named, full-array physical Φ⁰ update composed
with the genuine initial B_c/shear and the original Q-projection. -/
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
    klDiv P ((heatLaw Pbase 1).prod (stdGaussian (Space d)))≠⊤ →
      let Φ := VisitImpulseNativeExactHead.formula F J ∘
        VisitImpulseNativeExactLocal.formula (h:=depth) F g₁ g₂
      let read := fun z : State d n=>(z.1+b • Q.adjoint z.2-(1/2:ℝ) • J.adjoint z.2,Q.adjoint z.2)
      let law := (μ.map Φ).map read
      let S := (heatLaw Pbase (1-b^2)).prod (stdGaussian (Space d))
      klDiv law S≠⊤ ∧
      (klDiv law S).toReal -
        (klDiv P ((heatLaw Pbase 1).prod (stdGaussian (Space d)))).toReal ≤
          ∫ z,(∑ w : N p depth,rawDefect F g₁ g₂ 1 w z)+
            VisitImpulseNativeStaticRootPack.rootDefect F Pbase J z ∂μ := by
  intro p F n nw H n₀ ζ eqn μ P e₀ e b root Q J hH Φ read law S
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
  obtain ⟨tape,hT,hRun,hDef⟩ :=
    VisitImpulseNativeExactLocal.actual hA hK hdy hCut hk hU hSC hLip x₀ hmode
      depth hd g₁ g₂ Pbase μ hMom
  obtain ⟨head,hHead,hHeadRead,hHeadRN⟩ :=
    VisitImpulseInitialAmbientRN.shear F hp hsmall hF Pbase J hJ (c:=1/2) (by norm_num)
  have hExact := VisitImpulseNativeExactHead.shape F J hJ head hHeadRead
  obtain ⟨_,_,_,_,hRI,hJM⟩ :=
    VisitImpulseNativeStaticRootPack.actual F hp hsmall hF Pbase J hJ μ hMom
  let jRoot := VisitImpulseNativeStaticRootPack.rootDefect F Pbase J
  have hRootEq (z : State d n) :
      jRoot z=VisitImpulseInitialBlockRN.defect F z.1 (J.adjoint z.2)+
        (logDensity Pbase 1 z.1-logDensity Pbase (1-(1/2:ℝ)^2) (head z).1) := by
    unfold jRoot VisitImpulseNativeStaticRootPack.rootDefect
    rw [(hHeadRead z).1]
  have hHeadDef := hHeadRN.trans (ae_of_all _ fun z=>(hRootEq z).symm)
  have hJR (z : State d n) : jRoot (run tape z)=jRoot z := by
    rw [hRun]
    have hZ := VisitImpulseNativeExactLocalReads.root (h:=depth) F g₁ g₂ z
    unfold jRoot VisitImpulseNativeStaticRootPack.rootDefect
    rw [hZ.1,hZ.2]
  have hRIT : Integrable jRoot (μ.map (run tape)) := by
    apply (integrable_map_measure hJM.aestronglyMeasurable (run_measurable tape).aemeasurable).2
    exact hRI.congr (ae_of_all _ fun z=>(hJR z).symm)
  have hsrc := VisitImpulseEntropyEndpoint.fixed_length P Pbase (baseMeasure d) Y'
    (cast_measurable eqn Y (taggedArray_measurable _))
    (cast_standard eqn (baseMeasure d) Y hY) e root he
    (show (1/2:ℝ)∈Icc 0 1 by constructor <;> norm_num) hs hej hH
  dsimp only at hsrc
  rw [←hν] at hsrc
  obtain ⟨hFin,hUpper⟩ := hsrc tape hT head hHead jRoot hHeadDef hRIT
  have hMap : (head ∘ run tape : State d n→State d n)=Φ :=
    congrArg₂ (fun a b : State d n→State d n=>a ∘ b) hExact hRun
  rw [hMap] at hFin hUpper
  have hSum (z : State d n) : VisitImpulseEntropyChain.defect tape z=
      ∑ w : N p depth,rawDefect F g₁ g₂ 1 w z :=
    (hDef z).trans (VisitImpulseNativeStaticDefectSplit.descending_sum _)
  have hAvg : (∫ z,VisitImpulseEntropyChain.defect tape z+jRoot (run tape z) ∂μ)=
      ∫ z,(∑ w : N p depth,rawDefect F g₁ g₂ 1 w z)+jRoot z ∂μ :=
    integral_congr_ae (ae_of_all _ (fun z=>congrArg₂ (·+·) (hSum z) (hJR z)))
  exact ⟨hFin,hUpper.trans_eq hAvg⟩

end
end ColdStartV13.VisitImpulseNativeExactProjection
#print axioms ColdStartV13.VisitImpulseNativeExactProjection.actual
