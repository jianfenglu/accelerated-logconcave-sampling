import ColdStartV13.VisitImpulseActualStaticConsumer

namespace ColdStartV13.VisitImpulseNativeStaticRootPack
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.InitialBlockCoordinates
open ColdStartV13.HeatTail ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitImpulseInitialBlockRN ColdStartV13.ExponentialSquareMoment
noncomputable section
variable {d n p : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "E" => State d n

def rootDefect (F : Frame p q L X) (Pbase : Measure X) (J : X→L[ℝ]A) (z : E) : ℝ :=
  let Z := J.adjoint z.2
  defect F z.1 Z+(logDensity Pbase 1 z.1-
    logDensity Pbase (1-(1/2:ℝ)^2) (z.1+(1/2:ℝ) • initialBlock F (z.1,Z)))

/-- Exact initial Gaussian reference and position shear, separately
from the native local tape and its output projection. The root log
is integrable on the actual raw source and depends only on old X,Z. -/
theorem actual (F : Frame p q L X) (hp : 1≤p)
    (hsmall : F.lip*(1-F.lip*F.rootBound)⁻¹<1)
    (hF : ∀ u : ℝ,0<u→u≤1→ContDiff ℝ 1 (F.force u))
    (Pbase : Measure X) [IsProbabilityMeasure Pbase]
    (J : X→L[ℝ]A) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : HasMoment μ) :
    let R := (heatLaw Pbase 1).prod (stdGaussian A)
    let S := (heatLaw Pbase (1-(1/2:ℝ)^2)).prod (stdGaussian A)
    let j := rootDefect F Pbase J
    ∃ head : E≃ᵐE, R.map head≪S ∧
      (∀ z,(head z).1=z.1+(1/2:ℝ) • initialBlock F (z.1,J.adjoint z.2) ∧
        J.adjoint (head z).2=initialBlock F (z.1,J.adjoint z.2)) ∧
      (fun z=>llr (R.map head) S (head z))=ᵐ[R] j ∧
      Integrable j μ ∧ Measurable j := by
  intro R S j
  obtain ⟨head,hHead,hRead,hDef⟩ := VisitImpulseInitialAmbientRN.shear F hp hsmall hF
    Pbase J hJ (c:=1/2) (by norm_num)
  have hEq (z : E) : j z=defect F z.1 (J.adjoint z.2)+
      (logDensity Pbase 1 z.1-logDensity Pbase (1-(1/2:ℝ)^2) (head z).1) := by
    unfold j rootDefect
    rw [(hRead z).1]
  let Z := (ContinuousLinearMap.fst ℝ X A).prod (J.adjoint.comp (ContinuousLinearMap.snd ℝ X A))
  have hM : Measurable j := by
    rw [show j=(fun z : E=>defect F z.1 (J.adjoint z.2)+
      (logDensity Pbase 1 z.1-logDensity Pbase (1-(1/2:ℝ)^2) (head z).1)) from funext hEq]
    exact ((VisitImpulseInitialAmbientRN.defect_joint_measurable F hF).comp Z.continuous.measurable).add
      (((logDensity_contDiff Pbase (by norm_num) 1).continuous.measurable.comp measurable_fst).sub
        ((logDensity_contDiff Pbase (by norm_num) 1).continuous.measurable.comp
          (measurable_fst.comp head.measurable)))
  have hI : Integrable j μ :=
    VisitImpulseRootRawIntegrable.initial_sheared_raw hμ F hp hsmall hF Pbase (c:=1/2)
      (by norm_num) (fun z : E=>Z z) ⟨_,Z.lipschitzWith⟩
  exact ⟨head,hHead,fun z=>⟨(hRead z).1,(hRead z).2.2⟩,
    hDef.trans (ae_of_all _ fun z=>(hEq z).symm),hI,hM⟩

end
end ColdStartV13.VisitImpulseNativeStaticRootPack
#print axioms ColdStartV13.VisitImpulseNativeStaticRootPack.actual
