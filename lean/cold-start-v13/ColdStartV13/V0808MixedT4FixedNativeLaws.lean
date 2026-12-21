import ColdStartV13.V0808MixedT4FixedCEGlue
import ColdStartV13.V0808MixedT4RawScalarTape
import ColdStartV13.V0808MixedHeldNormalizedSideLaw

/-! Exact kept-array and fresh-noise transport for the native signed time
correction. No scalar, derivative, or price is used in these laws. -/
namespace ColdStartV13.V0808MixedT4FixedNativeLaws
open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideFactor (retainedSwap retainedSwap_prob swapSpare)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideKernel)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained)
open ColdStartV13.V0808MixedT4RawScalarTape (Ret High exact_face split_meas)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

abbrev Face (D : Inputs d) := D.Erased×S

def facePerm (D : Inputs d) : High D ≃ᵐ Face D :=
  ((MeasurableEquiv.prodComm : Ret D ≃ᵐ D.Erased×X).prodCongr
    (MeasurableEquiv.refl X)).trans MeasurableEquiv.prodAssoc

def noisePerm (D : Inputs d) : (High D×X) ≃ᵐ (D.Erased×(S×X)) :=
  ((facePerm D).prodCongr (MeasurableEquiv.refl X)).trans MeasurableEquiv.prodAssoc

def sideMeasure (D : Inputs d) (ν : Measure (Ret D)) : Measure D.Erased :=
  (retainedSwap ν).fst

instance sideMeasure_prob (D : Inputs d) (ν : Measure (Ret D)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (sideMeasure D ν) := by
  let : IsProbabilityMeasure (retainedSwap ν) := retainedSwap_prob ν
  unfold sideMeasure
  infer_instance

def side (D : Inputs d) (ν : Measure (Ret D)) [IsProbabilityMeasure ν]
    (κ : Kernel (Ret D) X) (β : ℝ) : Kernel D.Erased S := by
  let : IsProbabilityMeasure (retainedSwap ν) := retainedSwap_prob ν
  exact sideKernel (retainedSwap ν) κ β

instance side_markov (D : Inputs d) (ν : Measure (Ret D)) [IsProbabilityMeasure ν]
    (κ : Kernel (Ret D) X) [IsMarkovKernel κ] (β : ℝ) : IsMarkovKernel (side D ν κ β) := by
  let : IsProbabilityMeasure (retainedSwap ν) := retainedSwap_prob ν
  change IsMarkovKernel (sideKernel (retainedSwap ν) κ β)
  infer_instance

/-- In the exact two factors, changing precision never changes the unit
prefix, and hence never changes the conditional latent spare kernel. -/
theorem lower_split (D : Inputs d) {E : D.Ambient≃D.Ambient} {p v : ℝ}
    (rp : D.Factor E p) (rv : D.Factor E v) :
    (D.fullLaw E p).map (split D.spare)=
      retained D E ⊗ₘ observe (K D rv) (absoluteGain D.retainedMass p) := by
  have hUnit : rp.unitDensity=rv.unitDensity :=
    V0808MixedHeldScheduledOU.density_unique _ _ rp.unitSmooth.continuous
      rv.unitSmooth.continuous (fun y=>(rp.unitPos y).le) (fun y=>(rv.unitPos y).le)
      (rp.unitLaw.symm.trans rv.unitLaw)
  change (D.fullLaw E p).map (split D.spare)=retained D E ⊗ₘ observe
    (unitSpare D.spare rv.unitDensity) (absoluteGain D.retainedMass p)
  rw [←hUnit]
  exact rp.fullSplit

/-- Exact original face law and its same-sample projection. -/
theorem face_map (D : Inputs d) (Γ : Measure D.Ambient)
    (ν : Measure (Ret D)) [IsProbabilityMeasure ν]
    (κ : Kernel (Ret D) X) [IsMarkovKernel κ] (β : ℝ)
    (h : Γ.map (split D.spare)=ν ⊗ₘ observe κ β) :
    Γ.map (face D.spare)=sideMeasure D ν ⊗ₘ side D ν κ β ∧
    MeasurePreserving (facePerm D) (Γ.map (split D.spare)) (sideMeasure D ν ⊗ₘ side D ν κ β) := by
  let R := retainedSwap ν
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  have hFace : Γ.map (face D.spare)=R.fst ⊗ₘ (R.condKernel ⊗ₖ swapSpare (observe κ β)) :=
    V0808InitialHeldSideFactor.actual D.spare Γ ν (observe κ β) h
  have hPerm : (facePerm D : High D→Face D) ∘ split D.spare=face D.spare :=
    (exact_face D).symm
  refine ⟨hFace,⟨(facePerm D).measurable,?_⟩⟩
  rw [Measure.map_map (facePerm D).measurable (split_meas D),hPerm]
  exact hFace

/-- Product with the very same independent Gaussian after rebracketing the
literal face equivalence. -/
theorem noise_map (D : Inputs d) (Γ : Measure (High D)) [SFinite Γ]
    (ν : Measure (Ret D)) [IsProbabilityMeasure ν]
    (κ : Kernel (Ret D) X) [IsMarkovKernel κ] (β : ℝ)
    (h : Γ.map (facePerm D)=sideMeasure D ν ⊗ₘ side D ν κ β) :
    MeasurePreserving (noisePerm D) (Γ.prod (stdGaussian X))
      (sideMeasure D ν ⊗ₘ ((side D ν κ β).prod (Kernel.const D.Erased (stdGaussian X)))) := by
  let γ := stdGaussian X
  let π : (Face D×X)≃ᵐ D.Erased×(S×X) := MeasurableEquiv.prodAssoc
  refine ⟨(noisePerm D).measurable,?_⟩
  change (Γ.prod γ).map (π ∘ Prod.map (facePerm D) id)=_
  rw [←Measure.map_map π.measurable ((facePerm D).measurable.prodMap measurable_id),
    ←Measure.map_prod_map Γ γ (facePerm D).measurable measurable_id,Measure.map_id,h]
  exact V0808MixedT4FixedCEGlue.assoc_const (sideMeasure D ν) (side D ν κ β) γ

end
end ColdStartV13.V0808MixedT4FixedNativeLaws
#assert_standard_axioms ColdStartV13.V0808MixedT4FixedNativeLaws.lower_split
#assert_standard_axioms ColdStartV13.V0808MixedT4FixedNativeLaws.face_map
#assert_standard_axioms ColdStartV13.V0808MixedT4FixedNativeLaws.noise_map
