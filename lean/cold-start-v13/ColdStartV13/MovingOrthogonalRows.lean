import ColdStartV13.ObservationAdjoint
import ColdStartV13.ClockWeightedSkew

/-! Tested score and instantaneous continuity velocity under moving
orthonormal rows. All conditional means are on the actual output
sigma-algebra. The velocity correction is the symmetric Hessian
paired with a skew operator, and is identically zero. -/

open MeasureTheory InnerProductSpace Filter Set
open scoped Topology RealInnerProductSpace
open ColdStartV13.ObservationAdjoint
open ColdStartV13.ClockWeightedSkew

namespace ColdStartV13.MovingOrthogonalRows

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The score part of Eq. (linear) in its weak, tested form. -/
theorem projection_score (ν : Measure X) [IsFiniteMeasure ν]
    (L : X →L[ℝ] Y) (r : X → X) (P : Y → Y)
    (hLL : L.comp L.adjoint = ContinuousLinearMap.id ℝ Y)
    (hP : StronglyMeasurable P) (hr : Integrable (L ∘ r) ν)
    (hCE : ν[L ∘ r | MeasurableSpace.comap L inferInstance] =ᵐ[ν] P ∘ L)
    (φ : Y → ℝ) (hφ : ContDiff ℝ 1 φ) (u : Y)
    (hInt : Integrable (fun x => φ (L x) * ⟪u, L (r x)⟫_ℝ) ν)
    (hOut : Integrable (fun y => φ y * ⟪u, y⟫_ℝ) (Measure.map L ν))
    (hStein : (∫ x, φ (L x) * ⟪L.adjoint u, x - r x⟫_ℝ ∂ν) =
      ∫ x, fderiv ℝ (φ ∘ L) x (L.adjoint u) ∂ν) :
    (∫ y, fderiv ℝ φ y u ∂Measure.map L ν) =
      ∫ y, φ y * ⟪u, y - P y⟫_ℝ ∂Measure.map L ν := by
  have hD (x : X) :
      fderiv ℝ (φ ∘ L) x (L.adjoint u) = fderiv ℝ φ (L x) u := by
    rw [fderiv_comp x (hφ.differentiable one_ne_zero _) L.differentiableAt, L.fderiv]
    change fderiv ℝ φ (L x) ((L.comp L.adjoint) u) = _
    rw [hLL]
    rfl
  let k : Y → Y →L[ℝ] ℝ := fun y => φ y • innerSL ℝ u
  have hk : StronglyMeasurable k := hφ.continuous.stronglyMeasurable.smul stronglyMeasurable_const
  have hObs := conditional_pair_map ν L.continuous.measurable k hk (L ∘ r) hr (by simpa [k] using hInt) P hP hCE
  have hMapP : Integrable (fun y => φ y * ⟪u, P y⟫_ℝ) (Measure.map L ν) := by
    have hm : AEStronglyMeasurable (fun y => φ y * ⟪u, P y⟫_ℝ) (Measure.map L ν) :=
      hφ.continuous.stronglyMeasurable.aestronglyMeasurable.mul
        ((innerSL ℝ u).continuous.comp_stronglyMeasurable hP).aestronglyMeasurable
    rw [integrable_map_measure hm L.continuous.measurable.aemeasurable]
    have hk' := hk.comp_measurable (comap_measurable L)
    have hProd : Integrable (fun x => k (L x) ((L ∘ r) x)) ν := by
      simpa [k] using hInt
    have hi' := condExp_bilin_of_stronglyMeasurable_left
      (ContinuousLinearMap.apply ℝ ℝ (E:=Y)).flip hk' hProd hr
    have hCond : Integrable
        (ν[(fun x => k (L x) ((L ∘ r) x)) | MeasurableSpace.comap L inferInstance]) ν :=
      integrable_condExp
    refine hCond.congr ?_
    filter_upwards [hi', hCE] with x hx hy
    change _ = k (L x) (P (L x))
    exact hx.trans (congrArg (fun y => k (L x) y) hy)
  have hFun (x : X) : ⟪L.adjoint u, x - r x⟫_ℝ = ⟪u, L x⟫_ℝ - ⟪u, L (r x)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub, inner_sub_right]
  simp_rw [hFun, mul_sub, hD] at hStein
  have hDmeas : AEStronglyMeasurable (fun y => fderiv ℝ φ y u) (Measure.map L ν) :=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
  rw [integral_map L.continuous.measurable.aemeasurable hDmeas]
  have hOut' : Integrable (fun x => φ (L x) * ⟪u, L x⟫_ℝ) ν :=
    hOut.comp_measurable L.continuous.measurable
  rw [← hStein, integral_sub hOut' hInt]
  simp_rw [inner_sub_right, mul_sub]
  rw [integral_sub hOut hMapP]
  rw [integral_map L.continuous.measurable.aemeasurable hOut.aestronglyMeasurable]
  simpa [k] using congrArg (fun v => (∫ x, φ (L x) * ⟪u, L x⟫_ℝ ∂ν) - v) hObs

end
end ColdStartV13.MovingOrthogonalRows
