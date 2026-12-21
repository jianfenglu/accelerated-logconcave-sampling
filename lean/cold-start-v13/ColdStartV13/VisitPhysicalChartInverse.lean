import ColdStartV13.VisitScoreBlockCoordinates
namespace ColdStartV13.VisitPhysicalChartInverse
open Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitInverseScoreBanks
open scoped ContDiff
noncomputable section
variable {B ι : Type} [Fintype B] [Fintype ι] [DecidableEq B]
local notation "W" => V (B×ι)
local notation "Op" => W→L[ℝ]W

open ColdStartV13.VisitScoreBlockCoordinates
def chart (b : B) (r : ℝ) (base : W) (P : W→W) (y : W) : W :=
  let z := C b r⁻¹ (y-base)
  base+C b r (z+P z)

theorem chart_derivative (b : B) {r : ℝ} (hr : 0<r) (base : W) (P : W→W)
    (hp : ContDiff ℝ ω P) (z : W) :
    fderiv ℝ (chart b r base P) (base+C b r z)=
      ((C b r).comp (A (fderiv ℝ P) z)).comp (C b r⁻¹) := by
  let y := base+C b r z
  let read := fun v : W=>C b r⁻¹ (v-base)
  have hrw : read y=z := by
    dsimp only [read,y]
    rw [add_sub_cancel_left,←comp_apply,C_comp_C,inv_mul_cancel₀ hr.ne',C_one,id_apply]
  have h1 : HasFDerivAt read (C b r⁻¹) y := by
    have hh := ((C (ι:=ι) b r⁻¹).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const base))
    rw [comp_id] at hh
    exact hh
  have h2 : HasFDerivAt (fun v : W=>v+P v) (A (fderiv ℝ P) z) (read y) := by
    rw [hrw]
    exact (hasFDerivAt_id z).add ((hp.differentiable (by simp) z).hasFDerivAt)
  have h3 := ((C (ι:=ι) b r).hasFDerivAt.comp (read y) h2).comp y h1
  exact (h3.const_add base).fderiv

theorem inverse_conj (b : B) {r : ℝ} (hr : 0<r) (M J : Op)
    (hj : M.comp J=ContinuousLinearMap.id ℝ W) (hj' : J.comp M=ContinuousLinearMap.id ℝ W) :
    let T := (C b r).comp M |>.comp (C b r⁻¹)
    let J₁ := (C b r).comp J |>.comp (C b r⁻¹)
    Ring.inverse T=J₁ := by
  intro T J₁
  have hh : (C (ι:=ι) b r⁻¹).comp (C b r)=ContinuousLinearMap.id ℝ W := by rw [C_comp_C,inv_mul_cancel₀ hr.ne',C_one]
  have hh' : (C (ι:=ι) b r).comp (C b r⁻¹)=ContinuousLinearMap.id ℝ W := by rw [C_comp_C,mul_inv_cancel₀ hr.ne',C_one]
  have hc (L R : Op) (h : L.comp R=ContinuousLinearMap.id ℝ W) :
      (((C b r).comp L).comp (C b r⁻¹)).comp (((C b r).comp R).comp (C b r⁻¹))=ContinuousLinearMap.id ℝ W := by
    ext v
    simp only [comp_apply]
    rw [←comp_apply (C b r⁻¹) (C b r),hh,id_apply,←comp_apply L R,h,id_apply,←comp_apply,hh',id_apply]
  let u : Opˣ := ⟨T,J₁,hc M J hj,hc J M hj'⟩
  exact Ring.inverse_unit u

theorem exact_deviation (b : B) {r : ℝ} (hr : 0<r) (base : W) (P : W→W)
    (hp : ContDiff ℝ ω P) (hsmall : ∀ z,‖fderiv ℝ P z‖≤1/2) (z : W) :
    Ring.inverse (fderiv ℝ (chart b r base P) (base+C b r z))-ContinuousLinearMap.id ℝ W=
       ((C b r).comp (E₀ (fderiv ℝ P) z)).comp (C b r⁻¹) := by
  let K := fderiv ℝ P
  have hK : ContDiff ℝ 2 K := hp.fderiv_right (by simp)
  obtain ⟨_,_,hj,hj',_⟩ := inverse_facts K hK hsmall
  rw [chart_derivative b hr base P hp z,inverse_conj b hr (A K z) (J K z) (hj z) (hj' z)]
  rw [E₀,comp_sub,sub_comp,comp_id,C_comp_C,mul_inv_cancel₀ hr.ne',C_one]

end
end ColdStartV13.VisitPhysicalChartInverse
#print axioms ColdStartV13.VisitPhysicalChartInverse.exact_deviation
