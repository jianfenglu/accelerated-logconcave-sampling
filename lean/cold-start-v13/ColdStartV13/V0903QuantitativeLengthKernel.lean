import ColdStartV13.V0903TimeOriginalFamily
import ColdStartV13.V0903QuantitativeSignedRead

/-! A lifted old history with a varying length is one Markov kernel;
building the kernel from its original Gaussian draws avoids a jointly
measurable choice of projected score densities. -/
namespace ColdStartV13.V0903QuantitativeLengthKernel
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning (Space ArraySpace lift)
open VisitNativeAncestralDensity (State)
open V0903TimeOriginalFamily (fill)
open VisitRankOneGaussian (replaceProjection)
open ComparisonEndpointKernels (parameterMap)
noncomputable section
variable {P:Type*}[MeasurableSpace P]{d n:ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)

theorem source (Λ:Measure (X×X))[IsProbabilityMeasure Λ](a:P→Fin (n+1)→ℝ)
    (ma:Measurable a)(C:S≃S)(mc:Measurable C):
    ∃κ:Kernel P S,IsMarkovKernel κ ∧ ∀t,κ t=(fill Λ (a t)).map C:=by
  let Q:=Λ.prod (stdGaussian A)
  let J:=fun t=>lift (d:=d) (a t)
  let B:=(X→L[ℝ]A)≃ₗᵢ[ℝ](A→L[ℝ]X)
  let A':B:=ContinuousLinearMap.adjoint
  have mJ:Measurable J:=(VisitLiteralColumnVelocity.liftColumnCLM (n+1) d).continuous.measurable.comp ma
  let read:=fun z:P×((X×X)×A)=>(z.2.1.1,replaceProjection (J z.1) z.2.1.2 z.2.2)
  have mr:Measurable read:=by
    let e:=fun z:P×((X×X)×A)=>J z.1
    have me:Measurable e:=mJ.comp measurable_fst
    have me':Measurable (fun z:P×((X×X)×A)=>(e z).adjoint):=A'.continuous.measurable.comp me
    have ev:Measurable (fun z:(X→L[ℝ]A)×X=>z.1 z.2):=(continuous_fst.clm_apply continuous_snd).measurable
    have ev':Measurable (fun z:(A→L[ℝ]X)×A=>z.1 z.2):=(continuous_fst.clm_apply continuous_snd).measurable
    have bank:Measurable (fun z:P×((X×X)×A)=>z.2.2):=measurable_snd.comp measurable_snd
    have mom:Measurable (fun z:P×((X×X)×A)=>z.2.1.2):=measurable_snd.comp (measurable_fst.comp measurable_snd)
    have pos:Measurable (fun z:P×((X×X)×A)=>z.2.1.1):=measurable_fst.comp (measurable_fst.comp measurable_snd)
    exact pos.prodMk (bank.add (ev.comp (me.prodMk (mom.sub (ev'.comp (me'.prodMk bank))))))
  let μ:=Kernel.const P Q
  let κ:=parameterMap μ (C ∘ read) (mc.comp mr)
  refine ⟨κ,inferInstance,fun t=>?_⟩
  change Q.map (fun z=>C (read (t,z)))=(Q.map (fun z=>read (t,z))).map C
  have m:Measurable (fun z=>read (t,z)):=mr.comp (measurable_const.prodMk measurable_id)
  exact (Measure.map_map mc m).symm
end
end ColdStartV13.V0903QuantitativeLengthKernel
#assert_standard_axioms ColdStartV13.V0903QuantitativeLengthKernel.source
