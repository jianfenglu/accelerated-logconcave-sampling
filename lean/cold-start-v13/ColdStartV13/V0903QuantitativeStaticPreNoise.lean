import ColdStartV13.V0903QuantitativeCompactLaw
import ColdStartV13.V0903QuantitativeStaticDefect
import ColdStartV13.VisitEdropNativePreNoiseLaw
import ColdStartV13.VisitImpulseNativeEntropyAverageTransfer
import ColdStartV13.V0903QuantitativeRefreshFiniteRead

/-! A qualitative finite-KL receipt on the original positive history. The
actual fixed compact static defect is integrable under the aggregate raw
input law over the realized old phase, fresh scalar draw, and fresh bank.
No positive-precision terminal estimate is needed for this finiteness. -/
namespace ColdStartV13.V0903QuantitativeStaticPreNoise
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity ComparisonTableTree
open VisitTerminalAllNodeTape VisitTerminalAllLabels VisitTerminalFullArrayPack
open VisitImpulseNativeCompactDefectRead VisitImpulseNativeStaticRootPack
open VisitImpulseNativeExactClockTerms
open VisitImpulseActualSourceParameters VisitImpulsePhysicalFibreDefect
open VisitImpulseScheduledFibrePrice VisitSparePhysical
open VisitEdropOriginalPairPack VisitEdropActualNoiseLayout VisitGaussianSupply
open VisitOuterArithmetic VisitLengthDensity ScheduledComparisonLaw HeatTail
open ClockScheduledHstarPrice ExponentialSquareMoment ComparisonPhysicalDraws
open ComparisonEndpointKernels RandomLengthDisintegration KineticLengthHistoryLaw
open scoped BigOperators ENNReal
noncomputable section
variable {d h:ℕ}

theorem sampled (C:Data d) (hh:h≤C.k) (ξ:ℝ)(hist:ℕ→ℝ×ℝ)(j time step:ℕ)
    (ν:Measure (Space d)) [IsProbabilityMeasure ν]
    (hOld:klDiv (phaseLaw C.frame h ξ hist (j+1)) ((heatLaw ν 1).prod (stdGaussian (Space d))) ≠ ⊤) :
    (∫⁻s,klDiv (preNoiseKernel C.frame h ξ (j+1) (pastLengths (j+1) hist,s))
      ((heatLaw ν (1-((1/2:ℝ)*s)^2)).prod (stdGaussian (Space d))) ∂VisitLengthDensity.law d step) ≠ ⊤ := by
  let F:=C.frame
  let P:=phaseLaw F h ξ hist (j+1)
  let probP : IsProbabilityMeasure P := (phaseLaw_hasMoment F h ξ hist (j+1)).1
  let μ:=P.prod (baseLaw C.p (h+1) d)
  let σ:=baseMeasure d
  let T:=fun v:Realization d × Input C.p (h+1) d=>
    (compiled (readScalar v.1 step 0) (readScalar v.1 step 1) v.2 : State d (M C.p h))
  have hT : Measurable T := (V0903QuantitativeCompactInput.continuous_pack (layout (p:=C.p) (h:=h))).measurable.comp
    (((VisitLengthDensity.sample_measurable step).comp measurable_fst).prodMk measurable_snd)
  let B:=(σ.prod μ).map T
  let probB : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have mB : HasMoment B := V0903QuantitativeCompactLaw.joint_moment (h:=h) F h ξ hist step j
  let J:=lift (d:=d) (basis (slot (p:=C.p) (h:=h) none))
  let f:=fun z:State d (M C.p h)=> (∑w:N C.p h,rawDefect F 0 0 1 w z)+ rootDefect F ν J z
  have hA:90≤C.A := by have := C.hA;omega
  have hF (u:ℝ) (hu:0<u) (_:u≤1) : ContDiff ℝ 1 (F.force u) :=
    (scheduled (r:=1) hA C.k16 rfl C.cut C.hk one_pos le_rfl C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 u hu
  have hs := root_small hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode
  have hJ := lift_isometry (d:=d) (basis (slot (p:=C.p) (h:=h) none)) (basis_unit _)
  obtain ⟨_,_,_,_,hRootI,hRootM⟩ := VisitImpulseNativeStaticRootPack.actual F C.p1 hs hF ν J hJ B mB
  obtain ⟨_,tape,_,_,_,hDef,hNodeI,hDM,_⟩ := @VisitImpulseNativeStaticTreePack.actual d C.A C.k C.s C.κ hA C.k16 rfl C.cut C.U
    C.hk C.hU C.hsc C.hlip C.x₀ C.hmode h hh 0 0 ν (inferInstanceAs (IsProbabilityMeasure ν)) B probB mB
  have hSum : VisitImpulseEntropyChain.defect tape = (fun z=>∑w:N C.p h,rawDefect F 0 0 1 w z) :=
    funext fun z=>(hDef z).trans (VisitImpulseNativeStaticDefectSplit.descending_sum _)
  have hfm : Measurable f := by rw [hSum] at hDM; exact hDM.add hRootM
  have hfi : Integrable f B := (integrable_finsetSum _ fun w _=>hNodeI w).add hRootI
  have hcomp : Integrable (f ∘ T) (σ.prod μ) := (integrable_map_measure hfm.aestronglyMeasurable hT.aemeasurable).1 hfi
  let old := klDiv P ((heatLaw ν 1).prod (stdGaussian (Space d)))
  let A:=fun s:ℝ=>klDiv (preNoiseKernel F h ξ (j+1) (pastLengths (j+1) hist,s))
    ((heatLaw ν (1-((1/2:ℝ)*s)^2)).prod (stdGaussian (Space d)))
  let W:=fun o:Realization d=> ∫z,f (T (o,z)) ∂μ
  have hw : Integrable W σ := hcomp.integral_prod_left
  have upper (o:Realization d) :
      A (sample step o) ≠ ⊤ ∧ (A (sample step o)).toReal-old.toReal≤W o := by
    let g₁:=readScalar o step 0
    let g₂:=readScalar o step 1
    let S:=(heatLaw ν (1-((1/2:ℝ)*sample step o)^2)).prod (stdGaussian (Space d))
    let τ:=VisitEdropNativeLawInput.source (h:=h) F ξ hist j time g₁ g₂
    obtain ⟨hf,hb⟩ := VisitImpulseNativeExactProjection.actual hA C.k16 rfl C.cut C.hk C.hU C.hsc
      C.hlip C.x₀ C.hmode h hh ξ hist j time g₁ g₂ ν hOld
    change klDiv (impulseLaw C h ξ hist j time g₁ g₂) S≠⊤ at hf
    change (klDiv (impulseLaw C h ξ hist j time g₁ g₂) S).toReal-old.toReal≤
       ∫z,(∑w:N C.p h,rawDefect F g₁ g₂ 1 w z)+rootDefect F ν J z ∂τ at hb
    have ea : klDiv (impulseLaw C h ξ hist j time g₁ g₂) S=A (sample step o) := by
      rw [VisitEdropNativePreNoiseLaw.actual C hh ξ hist j time g₁ g₂]; rfl
    rw [ea] at hf hb
    refine ⟨hf,hb.trans_eq ?_⟩
    have hfun :(fun z=>(∑w:N C.p h,rawDefect F g₁ g₂ 1 w z)+rootDefect F ν J z)=f := by
      funext z
      exact congrArg (·+rootDefect F ν J z) (Finset.sum_congr rfl fun w _=>
        V0903QuantitativeStaticDefect.raw_defect_no_length F g₁ g₂ 1 w z)
    rw [hfun]
    have eμ : μ.map (T ∘ fun z=>(o,z)) = τ := VisitEdropNativeLawInput.raw (h:=h) F C.p1 ξ hist j time g₁ g₂
    rw [←eμ]
    have hmap : Measurable (T ∘ fun z : Input C.p (h+1) d=>(o,z)) :=
      hT.comp (measurable_const.prodMk measurable_id)
    exact integral_map (μ:=μ) hmap.aemeasurable hfm.aestronglyMeasurable
  have he:= (VisitImpulseNativeEntropyAverageTransfer.actual σ old.toReal (fun o=>A (sample step o)) W hw
    (ae_of_all _ upper)).1
  exact ne_top_of_le_ne_top he (lintegral_map_le A (sample_measurable step).aemeasurable)
end
end ColdStartV13.V0903QuantitativeStaticPreNoise
#assert_standard_axioms ColdStartV13.V0903QuantitativeStaticPreNoise.sampled
#print axioms ColdStartV13.V0903QuantitativeStaticPreNoise.sampled
