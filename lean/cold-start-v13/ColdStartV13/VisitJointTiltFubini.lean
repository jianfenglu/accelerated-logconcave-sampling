import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact disintegration, in integral form, of a normalized joint log
tilt over its retained outer row. Positive fibre normalizers cancel
against the induced marginal weight. -/
namespace ColdStartV13.VisitJointTiltFubini
open MeasureTheory MeasureTheory.Measure Real
open scoped ENNReal
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

set_option maxHeartbeats 200000 in
theorem joint_tilt_fubini (μ : Measure X) [SFinite μ] [NeZero μ] (ν : Measure Y) [SFinite ν]
    (U g : X×Y → ℝ)
    (hI : Integrable (fun z => exp (U z)) (μ.prod ν))
    (hG : Integrable (fun z => exp (U z)*g z) (μ.prod ν)) :
    let Z := ∫ z, exp (U z) ∂μ.prod ν
    let Zy := fun y => ∫ x, exp (U (x,y)) ∂μ
    Integrable (fun y => (Zy y/Z)*(∫ x, g (x,y) ∂μ.tilted (fun x => U (x,y)))) ν ∧
    (∫ z, g z ∂(μ.prod ν).tilted U) =
      ∫ y, (Zy y/Z)*(∫ x, g (x,y) ∂μ.tilted (fun x => U (x,y))) ∂ν := by
  let Z := ∫ z, exp (U z) ∂μ.prod ν
  let Zy := fun y => ∫ x, exp (U (x,y)) ∂μ
  have hD : Integrable (fun z => exp (U z)/Z*g z) (μ.prod ν) :=
    (hG.div_const Z).congr (ae_of_all _ fun z => by dsimp; ring)
  have hA : (fun y => ∫ x, exp (U (x,y))/Z*g (x,y) ∂μ) =ᵐ[ν]
      (fun y => (Zy y/Z)*(∫ x, g (x,y) ∂μ.tilted (fun x => U (x,y)))) := by
    filter_upwards [hI.prod_left_ae] with y hy
    have hz : 0 < Zy y := integral_exp_pos hy
    change _ = (Zy y/Z)*(∫ x, g (x,y) ∂μ.tilted (fun x => U (x,y)))
    rw [integral_tilted]
    simp only [smul_eq_mul]
    change (∫ x, exp (U (x,y))/Z*g (x,y) ∂μ) =
      (Zy y/Z)*(∫ x, exp (U (x,y))/Zy y*g (x,y) ∂μ)
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      field_simp [hz.ne']
  refine ⟨hD.integral_prod_right.congr hA,?_⟩
  change _ = ∫ y, (Zy y/Z)*(∫ x, g (x,y) ∂μ.tilted (fun x => U (x,y))) ∂ν
  rw [integral_tilted]
  simp only [smul_eq_mul]
  change (∫ z, exp (U z)/Z*g z ∂μ.prod ν) =
    ∫ y, (Zy y/Z)*(∫ x, g (x,y) ∂μ.tilted (fun x => U (x,y))) ∂ν
  rw [integral_prod_symm _ hD]
  exact integral_congr_ae hA

end
end ColdStartV13.VisitJointTiltFubini

open ColdStartV13.VisitJointTiltFubini
#print axioms joint_tilt_fubini
