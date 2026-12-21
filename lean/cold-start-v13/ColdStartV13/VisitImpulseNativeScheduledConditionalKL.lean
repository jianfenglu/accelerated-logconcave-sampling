import ColdStartV13.VisitImpulseNativeConditionalKL
import ColdStartV13.VisitImpulseNativeExactProjection

namespace ColdStartV13.VisitImpulseNativeScheduledConditionalKL
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice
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
open ColdStartV13.InitialBlockCoordinates ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainRN
open ColdStartV13.VisitImpulseOrthogonalSlot ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitImpulseNativeCompactDefectRead
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ}
local notation "X" => Space d

/-- Literal scheduled β=1 old tape, disintegrated at position and the
whole complement of this actual physical W,G pair. The old phase KL
is exactly the scheduled source entropy premise (available separately
for the same frame, depth and phase index); no moment or conditional
Gaussian assumption is supplied by the caller. -/
theorem actual (C : Data d) (depth : ℕ) (hd : depth≤C.k)
    {ξ : ℝ} (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ)
    (Pbase : Measure X) [IsProbabilityMeasure Pbase]
    (hOld : klDiv (phaseLaw C.frame depth ξ history (jstep+1))
      ((heatLaw Pbase 1).prod (stdGaussian X)) ≠ ⊤)
    (w : N C.p depth) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let n := M C.p depth
    let nw := size C.p depth
    let H := depth+1
    let n₀ := (paddedRows C.p H nw g₁ g₂).length
    let ζ : Fin n₀→ℝ := fun _=>1
    let eqn : n₀+1=n := congrArg (·+1) (paddedRows_length C.p H nw g₁ g₂)
    let μ := reindex eqn (inputLaw C.frame depth ξ history jstep H nw time g₁ g₂ (paths C.p depth) ζ)
    letI : IsProbabilityMeasure μ := VisitTerminalInputProbability.idx eqn _
      (VisitTerminalInputProbability.actual C.frame depth ξ history jstep H nw time g₁ g₂ (paths C.p depth) ζ)
    let i := slot (some (.inl w))
    let j := slot (some (.inr w))
    let Q := pairInsertion (d:=d) i j
    let hQ := pairInsertion_unit (d:=d) i j (VisitImpulseFrozenPhysicalCenter.slot_pair_not_eq w)
    let E := pairSideSplit (S:=X) Q hQ
    let ρ := μ.map E
    letI : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).2 inferInstance
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil w.val.2.1 (rayPath w.val)
    ∃ c : X × Complement Q → X, Measurable c ∧
      (∀ z : State d n, defect C.frame hr.1 hr.2 t (c (E z).1,(E z).2) =
        rawDefect C.frame g₁ g₂ t w z) ∧
      ∀ᵐ o ∂ρ.fst,
        let P := ρ.condKernel o
        let Θ := fun u b => phi0 C.frame hr.1 hr.2 u (c o,b)
        klDiv (P.map (Θ t)) (reference X) ≠ ⊤ ∧
        (klDiv (P.map (Θ t)) (reference X)).toReal -
          (klDiv (P.map (Θ 0)) (reference X)).toReal =
        ∫ b, defect C.frame hr.1 hr.2 t (c o,b) ∂P := by
  intro n nw H n₀ ζ eqn μ i j Q hQ E ρ hr
  have hA : 90≤C.A := by have := C.hA; omega
  let P := phaseLaw C.frame depth ξ history (jstep+1)
  let ν := heatLaw Pbase 1
  let : IsProbabilityMeasure P := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw Pbase 1
  let : IsProbabilityMeasure μ := VisitTerminalInputProbability.idx eqn _
    (VisitTerminalInputProbability.actual C.frame depth ξ history jstep H nw time g₁ g₂ (paths C.p depth) ζ)
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).2 inferInstance
  have hζ₀ (k : Fin n₀) : 0≤ζ k := by norm_num [ζ]
  have hζ₁ (k : Fin n₀) : ζ k≤1 := by norm_num [ζ]
  let Y (v : Realization d) := taggedArray (actualMixedTags H time g₁ g₂ (paths C.p depth)) v
  let Y' : Realization d→ArraySpace n d := eqn ▸ Y
  let e₀ := spareCompletion (reduced (paddedCoeff C.p H nw g₁ g₂) ζ)
  let e := fun k : Fin n=>e₀ (k.cast eqn.symm)
  obtain ⟨he₀,_,_,hY,hμ₀⟩ := VisitImpulseActualSourceParameters.source (ξ:=ξ) C.frame depth history jstep H nw time
    C.p1 g₁ g₂ (paths C.p depth) (paths_inj C.p depth) ζ hζ₀ hζ₁ rfl
  have he : ∑ k,e k^2=1 := (cast_coeff eqn e₀ (0 : Fin (n₀+1))).1.trans he₀
  have hμ : μ=liftInput P (baseMeasure d) Y' (lift (d:=d) e) := by
    change reindex eqn (inputLaw C.frame depth ξ history jstep H nw time g₁ g₂ (paths C.p depth) ζ)=_
    rw [hμ₀]
    exact cast_source eqn P (baseMeasure d) Y e₀
  have hFull : klDiv μ (ν.prod (stdGaussian (ArraySpace n d)))≠⊤ := by
    rw [hμ,source_entropy P ν (baseMeasure d) Y'
      (cast_measurable eqn Y (taggedArray_measurable _)) (cast_standard eqn (baseMeasure d) Y hY)
      _ (lift_isometry e he)]
    exact hOld
  let ν' := ν.prod (stdGaussian (Complement Q))
  have hSplit : (ν.prod (stdGaussian (ArraySpace n d))).map E = ν'.prod (reference X) :=
    pair_full_reference ν Q hQ
  have hρKL : klDiv ρ (ν'.prod (reference X))≠⊤ := by
    rw [←hSplit]
    exact ne_top_of_le_ne_top hFull (klDiv_map_le _ _ E.measurable)
  have hMom : HasMoment μ := by
    have Hm {m n : ℕ} (eq : m=n) (ν : Measure (State d m)) (hm : HasMoment ν) :
        HasMoment (reindex eq ν) := by subst n; exact hm
    exact Hm eqn _ (VisitTerminalUnitMoment.actual C.frame depth ξ history jstep H nw time g₁ g₂
      (paths C.p depth) (paths_inj C.p depth) ζ)
  obtain ⟨center,f,hC,hErase,_hf,_hfi,_hPhi,hCenter,_hObs⟩ := VisitImpulseActualAllBank.actual hA C.k16 rfl C.cut
    C.hk C.hU C.hsc C.hlip C.x₀ C.hmode depth hd
  have hPreM : Measurable (center w ∘ earlier level (level w) ∘ pack C.p depth d) := by
    rw [show (center w ∘ earlier level (level w) ∘ pack C.p depth d) =
      center w ∘ pack C.p depth d from funext (fun z => hErase w (pack C.p depth d z))]
    exact (hC w).2.continuous.measurable.comp (pack C.p depth d).continuous.measurable
  obtain ⟨c,hc,hcE⟩ := VisitImpulseFrozenPhysicalCenter.actual level w (center w) hPreM
  have hPair (z : State d n) : (E z).2=(pack C.p depth d z).2 w := by
    change (Q.adjoint z.2).ofLp=(readBlock i z.2,readBlock j z.2)
    exact pairInsertion_read i j z.2
  let A := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : N C.p depth=>X×X) w).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (pack C.p depth d))
  let R := fun z : State d n => (center w (pack C.p depth d z), A z)
  have hR := ((hC w).2.comp (pack C.p depth d).lipschitzWith).prodMk A.lipschitzWith
  obtain ⟨K,hK,hGrowth⟩ := VisitImpulseRootRawIntegrable.growth_lip R hR
  have hR₂ : MemLp R 2 μ := VisitImpulseClockTame.linear_memLp hMom R hR.continuous.measurable.aestronglyMeasurable hK hGrowth
  let r := fun z : (X × Complement Q) × (X × X) => (c z.1,z.2)
  have hrM : Measurable r := (hc.comp measurable_fst).prodMk measurable_snd
  have hrEq : r ∘ E=R := by
    funext z
    change (c (E z).1,(E z).2)=(center w (pack C.p depth d z),A z)
    exact Prod.ext ((hcE z).trans (hErase w (pack C.p depth d z))) (hPair z)
  have hr₂ : MemLp r 2 ρ := (memLp_map_measure_iff hrM.aestronglyMeasurable E.measurable.aemeasurable).2
    (hrEq.symm ▸ hR₂)
  refine ⟨c,hc,?_,VisitImpulseNativeConditionalKL.actual C hr.1 hr.2 ρ ν' hρKL c hc hr₂ ht⟩
  intro z
  have hSource := realized g₁ g₂ (pack C.p depth d z)
  have hCz := hCenter w g₁ g₂ (draw g₁ g₂ (pack C.p depth d z))
  have hCz' : center w (earlier level (level w) (pack C.p depth d z)) =
      centerRay C.frame g₁ g₂ w.val (draw g₁ g₂ (pack C.p depth d z)) :=
    (congrArg (fun v : B C.p depth d => center w (earlier level (level w) v)) hSource.symm).trans hCz
  exact congrArg (defect C.frame hr.1 hr.2 t) (Prod.ext ((hcE z).trans hCz') (hPair z))

end
end ColdStartV13.VisitImpulseNativeScheduledConditionalKL
#print axioms ColdStartV13.VisitImpulseNativeScheduledConditionalKL.actual
