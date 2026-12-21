import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHEBRootStarTable

/-! The original physical Hessian cross term is controlled by the original
sharp initial table ray and the unweighted perturbation square. The square
root is only used pointwise; we never postulate its joint measurability. -/
namespace ColdStartV13.V0808DirectCurvatureYoung
open Set MeasureTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitActualPathHessianPrice (pathPotential path_potential_regular pathRadius)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot hessianRoot_inner hessianRoot_adjoint)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.V0808InitialHEBRootStarTable (V star radius)
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)

def pair (C : Data d) (t : ℝ) (q : Q) (w : X) : ℝ :=
  fderiv ℝ (fderiv ℝ (V C t)) (q.1+t • B C.frame t q.1 q.2.1) q.2.2 w

theorem point (C : Data d) (u : C.ClockChoice) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (q : Q) (w : X) :
    2*|pair C t q w| ≤ Real.sqrt C.a*((star C t q).toReal+‖w‖^2) := by
  let W := pathPotential C.U C.a (C.w t u none).d
  let x := q.1+t • B C.frame t q.1 q.2.1
  have hWV : W=V C t := by
    change GaussianConvolution.smoothedPotential _ (pathRadius (C.w t u none).d)=_
    rw [radius]; rfl
  have hS := (path_potential_regular C.hk C.pars.1 (C.gain ht u none) C.hU C.hsc
    C.hlip C.x₀ C.hmode).2.1
  have hW : ContDiff ℝ 2 W := C.reg ht u none
  have hP (z v : X) : 0≤fderiv ℝ (fderiv ℝ W) z v v := (hS z v).1
  let R := hessianRoot W hW x
  have hh (v z : X) : inner ℝ (R v) (R z)=fderiv ℝ (fderiv ℝ W) x v z := by
    simpa only [R,hessianRoot_adjoint] using hessianRoot_inner W hW hP x v z
  have hsq (v : X) : ‖R v‖^2=fderiv ℝ (fderiv ℝ W) x v v := by
    simpa only [real_inner_self_eq_norm_sq] using hh v v
  have hbound : ‖R w‖≤Real.sqrt C.a*‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    rw [hsq,mul_pow,Real.sq_sqrt C.pars.1.le]
    exact (hS x w).2
  have hray : (star C t q).toReal=‖R q.2.2‖^2 := by
    unfold V0808InitialHEBRootStarTable.star
    rw [←hWV]
    change (ENNReal.ofReal (fderiv ℝ (fderiv ℝ W) x q.2.2 q.2.2)).toReal=_
    rw [←hsq,ENNReal.toReal_ofReal (sq_nonneg _)]
  have hpair : pair C t q w=inner ℝ (R q.2.2) (R w) := by
    unfold pair
    rw [←hWV]
    exact (hh _ _).symm
  rw [hpair,hray]
  calc
    2*|inner ℝ (R q.2.2) (R w)| ≤ 2*(‖R q.2.2‖*(Real.sqrt C.a*‖w‖)) :=
      mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hbound (norm_nonneg _))) (by norm_num)
    _ = Real.sqrt C.a*(2*‖R q.2.2‖*‖w‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖R q.2.2‖-‖w‖)]) (Real.sqrt_nonneg _)

end
end ColdStartV13.V0808DirectCurvatureYoung

#assert_standard_axioms ColdStartV13.V0808DirectCurvatureYoung.point
#print axioms ColdStartV13.V0808DirectCurvatureYoung.point
