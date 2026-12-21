import ColdStartV13.VisitActualFullMomentumProjection
import ColdStartV13.VisitActualRetainedSubarrayBayes
import ColdStartV13.VisitReducedArrayGainGeometry

namespace ColdStartV13.VisitReducedArrayGain

open MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open VisitArrayConditioning VisitGaussianSupply VisitController VisitSubarrayCoordinates
open VisitRetainedArrayBayes VisitActualRetainedSubarrayBayes
open VisitActualFullMomentumProjection VisitRankOneGaussian VisitSpareAttenuation
open VisitReducedInitialRow VisitReducedArrayGainGeometry VisitSparePhysical
open VisitSpareRead VisitSpareSource VisitPhysicalSourceKernels VisitSourceSpareFibreLaw
open VisitMomentumClock VisitMomentumSemigroup HeatMarkCoupling OUIntegratedMark OUJointMark
open InformationTheory VisitFullArrayMomentumScore VisitSparePrecisionSpeed
open scoped MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

/-- Use the true retained marginal of the enlarged reduced array, not a
postulated projection law or an independently chosen lower observable. -/
theorem reduced_enlarged_vector_projected {n d : ℕ}
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (e ζ : Fin n → ℝ)
    (he : ∑ i, (e i)^2 ≤ 1/128) (hζ₀ : ∀ i, 0≤ζ i) (hζ₁ : ∀ i, ζ i≤1)
    {b p v : ℝ} (hb : 0 < b) (hbmass : b^2 = ∑ i, (reduced e ζ i)^2)
    (hp : 10 ≤ p) (hpv : p < v) (hK : klDiv μ (stdGaussian (Space d)) ≠ ⊤) :
    let Q := lift (d:=d) (spareCompletion (reduced e ζ))
    let R := keep (d:=d) (Fin.castSuccEmb (n:=n))
    let J := lift (d:=d) (fun k => reduced e ζ k / b)
    let κ (q : ℝ) := sourceSpareKernel (posteriorReadKernel μ J b) (fun _ => b^2)
      (fun y => b • J.adjoint y) q
    let t := ouPrecisionClock (b^2) v p
    ∀ᵐ A ∂(keptSourceJoint μ Q R).fst,
      let Z := coupledLaw (κ v A)
      Z.map (ouObserved t) = κ p A ∧
      Z[(fun w => fullReadoutMark μ b v (J.adjoint A) (priorPoint w)) |
        (inferInstance : MeasurableSpace (Space d)).comap (ouObserved t)] =ᵐ[Z]
        fun w => fullReadoutMark μ b p (J.adjoint A) (ouObserved t w) := by
  intro Q R J κ t
  have hbudget : b^2 ≤ 1/128 := hbmass.le.trans ((reduced_mass e ζ hζ₀ hζ₁).trans he)
  have hnorm : ∑ k, (reduced e ζ k / b)^2 = 1 := by
    simp_rw [div_pow]
    rw [← Finset.sum_div, ← hbmass, div_self (pow_ne_zero _ hb.ne')]
  have hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ (Space d) :=
    lift_isometry _ hnorm
  have hcol : R.comp Q = b • J := by
    change (keep (d:=d) (Fin.castSuccEmb (n:=n))).comp
      (lift (spareCompletion (reduced e ζ))) = b • lift (fun k => reduced e ζ k / b)
    rw [keep_lift]
    ext x k
    simp only [spareCompletion, Fin.castSuccEmb_apply, Fin.snoc_castSucc,
      lift_apply, smul_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hb.ne']
  have hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ (Space d) :=
    reduced_complement_complete e ζ he hζ₀ hζ₁
  have hEq : keptSourceJoint μ Q R = sourceRetainedJoint μ J b :=
    actual_kept_joint_law μ Q R J hQ (keep_coisometry _) hJ (b := b)
      (hbudget.trans (by norm_num)) hcol
  rw [hEq]
  exact actual_array_vector_momentum_projected μ J hJ (b := b) hbudget hp hpv hK

/-- Joint law produced from the exact indexed controller tape and the
prior momentum, retaining the rows through the fixed read map. -/
def indexedKeptSourceJoint {d n : ℕ} (μ : Measure (Space d)) (grid time : ℕ)
    (Q : Space d →L[ℝ] ArraySpace (n+1) d)
    (R : ArraySpace (n+1) d →L[ℝ] ArraySpace n d) :
    Measure (ArraySpace n d × Space d) :=
  (μ.prod (baseMeasure d)).map
    (fun z => (R (replaceProjection Q z.1 (indexedArray grid time (n+1) z.2)), z.1))

theorem indexedKeptSourceJoint_eq {d n : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (grid time : ℕ) (Q : Space d →L[ℝ] ArraySpace (n+1) d)
    (R : ArraySpace (n+1) d →L[ℝ] ArraySpace n d) :
    indexedKeptSourceJoint μ grid time Q R = keptSourceJoint μ Q R := by
  unfold indexedKeptSourceJoint keptSourceJoint
  refine indexedArray_map_from_product (n:=n+1) μ grid time
    (fun z => (R (replaceProjection Q z.1 z.2), z.1)) ?_
  unfold replaceProjection
  fun_prop

/-- At the actual sampled length, with every literal physical G coefficient
and all extra independent W rows represented, the two precision observations
share the kept array and the lower vector score is the conditional mean. -/
theorem actual_reduced_enlarged_vector_projected {d : ℕ}
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (grid H nw time : ℕ) (hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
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
    ∀ᵐ A ∂(indexedKeptSourceJoint μ grid time Q R).fst,
      let Z := coupledLaw (κ v A)
      Z.map (ouObserved t) = κ p A ∧
      Z[(fun w => fullReadoutMark μ b v (J.adjoint A) (priorPoint w)) |
        (inferInstance : MeasurableSpace (Space d)).comap (ouObserved t)] =ᵐ[Z]
        fun w => fullReadoutMark μ b p (J.adjoint A) (ouObserved t w) := by
  intro e η b Q R J κ t
  rw [indexedKeptSourceJoint_eq]
  obtain ⟨hb, hmass, _⟩ := padded_reduced_parameters grid H nw hgrid g₁ g₂ ζ hζ₀ hζ₁ hroot
  exact reduced_enlarged_vector_projected μ e ζ
    (paddedCoeff_mass grid H nw hgrid g₁ g₂) hζ₀ hζ₁ hb hmass hp hpv hK


end
end ColdStartV13.VisitReducedArrayGain

