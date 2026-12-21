import ColdStartV13.VisitReducedArrayGain
import ColdStartV13.VisitActualMixedGainTape

namespace ColdStartV13.VisitActualMixedGainProjection

open MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open VisitArrayConditioning VisitGaussianSupply VisitController VisitSubarrayCoordinates
open VisitRetainedArrayBayes VisitActualRetainedSubarrayBayes
open VisitActualFullMomentumProjection VisitRankOneGaussian VisitSpareAttenuation
open VisitReducedInitialRow VisitReducedArrayGainGeometry VisitReducedArrayGain
open VisitActualMixedGainTape VisitSparePhysical
open VisitSpareRead VisitSpareSource VisitPhysicalSourceKernels VisitSourceSpareFibreLaw
open VisitMomentumClock VisitMomentumSemigroup HeatMarkCoupling OUIntegratedMark OUJointMark
open InformationTheory VisitFullArrayMomentumScore VisitSparePrecisionSpeed
open scoped MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

/-- Joint law produced from the exact indexed controller tape and the
prior momentum, retaining the rows through the fixed read map. -/
def mixedKeptSourceJoint {p d n : ℕ} (μ : Measure (Space d)) (tags : Fin (n+1) → VectorTag p)
    (Q : Space d →L[ℝ] ArraySpace (n+1) d)
    (R : ArraySpace (n+1) d →L[ℝ] ArraySpace n d) :
    Measure (ArraySpace n d × Space d) :=
  (μ.prod (baseMeasure d)).map
    (fun z => (R (replaceProjection Q z.1 (taggedArray tags z.2)), z.1))

theorem mixedKeptSourceJoint_eq {p d n : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (tags : Fin (n+1) → VectorTag p) (hTags : Function.Injective tags)
    (Q : Space d →L[ℝ] ArraySpace (n+1) d)
    (R : ArraySpace (n+1) d →L[ℝ] ArraySpace n d) :
    mixedKeptSourceJoint μ tags Q R = keptSourceJoint μ Q R := by
  unfold mixedKeptSourceJoint keptSourceJoint
  refine taggedArray_map_from_product μ tags hTags
    (fun z => (R (replaceProjection Q z.1 z.2), z.1)) ?_
  unfold replaceProjection
  fun_prop

/-- At the actual sampled length, with every literal physical G coefficient
and all extra independent W rows represented, the two precision observations
share the kept array and the lower vector score is the conditional mean. -/
theorem actual_mixed_reduced_vector_projected {grid d : ℕ}
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (H nw time : ℕ) (hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1)
    (hroot : ζ ⟨0, by simp [paddedRows]⟩ = 1)
    {p v : ℝ} (hp : 10 ≤ p) (hpv : p < v)
    (hK : klDiv μ (stdGaussian (Space d)) ≠ ⊤) :
    let e := paddedCoeff grid H nw g₁ g₂
    let η := reduced e ζ
    let b := √(∑ i, (η i)^2)
    let Q := lift (d:=d) (spareCompletion (η))
    let R := keep (d:=d) (Fin.castSuccEmb (n:=(paddedRows grid H nw g₁ g₂).length))
    let J := lift (d:=d) (fun k => η k / b)
    let κ (q : ℝ) := sourceSpareKernel (posteriorReadKernel μ J b) (fun _ => b^2)
      (fun y => b • J.adjoint y) q
    let t := ouPrecisionClock (b^2) v p
    ∀ᵐ A ∂(mixedKeptSourceJoint μ (actualMixedTags H time g₁ g₂ paths) Q R).fst,
      let Z := coupledLaw (κ v A)
      Z.map (ouObserved t) = κ p A ∧
      Z[(fun w => fullReadoutMark μ b v (J.adjoint A) (priorPoint w)) |
        (inferInstance : MeasurableSpace (Space d)).comap (ouObserved t)] =ᵐ[Z]
        fun w => fullReadoutMark μ b p (J.adjoint A) (ouObserved t w) := by
  intro e η b Q R J κ t
  rw [mixedKeptSourceJoint_eq μ _ (actualMixedTags_injective H time g₁ g₂ paths hpaths)]
  obtain ⟨hb, hmass, _⟩ := padded_reduced_parameters grid H nw hgrid g₁ g₂ ζ hζ₀ hζ₁ hroot
  exact reduced_enlarged_vector_projected μ e ζ
    (paddedCoeff_mass grid H nw hgrid g₁ g₂) hζ₀ hζ₁ hb hmass hp hpv hK


end
end ColdStartV13.VisitActualMixedGainProjection
