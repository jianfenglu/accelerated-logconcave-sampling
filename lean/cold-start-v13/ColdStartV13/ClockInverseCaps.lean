import ColdStartV13.ClockCorrectedPair
import ColdStartV13.LocalZeroGainCoordinates

/-! Actual near-identity clock inverse has bounded operator norm and,
from the verified table Jacobian Lipschitz bound, bounded derivative. -/
namespace ColdStartV13.ClockInverseCaps
open ColdStartV13.ClockCorrectedPair ColdStartV13.ClockDifferentiatedExpectation
open ColdStartV13.LocalZeroGainBlock ColdStartV13.ComparisonTableTree
open scoped ContDiff NNReal
noncomputable section

variable {B R : Type*} [NormedAddCommGroup B] [NormedRing R]

theorem bounded_units_inverse_lipschitz {A : B→R} {K M : NNReal}
    (hA : LipschitzWith K A) (hU : ∀ z,IsUnit (A z)) (hM : ∀ z,‖Ring.inverse (A z)‖≤M) :
    LipschitzWith (M^2*K) (fun z => Ring.inverse (A z)) := by
  let W := fun z => Ring.inverse (A z)
  have hd (x y : B) : W x-W y=W x*(A y-A x)*W y := by
    have hl : W x*A x=1 := Ring.inverse_mul_cancel _ (hU x)
    have hr : A y*W y=1 := Ring.mul_inverse_cancel _ (hU y)
    rw [mul_sub,sub_mul,mul_assoc _ (A y),hr,mul_one,hl,one_mul]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist (W x) (W y) ≤ _
  rw [dist_eq_norm,dist_eq_norm,hd]
  have h := (hA.norm_sub_le y x)
  rw [norm_sub_rev y x] at h
  calc
    _ ≤ (‖W x‖*‖A y-A x‖)*‖W y‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ((M:ℝ)*((K:ℝ)*‖x-y‖))*(M:ℝ) :=
      mul_le_mul (mul_le_mul (hM x) h (norm_nonneg _) M.coe_nonneg) (hM y) (norm_nonneg _) (by positivity)
    _ = _ := by push_cast; ring

section Physical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L r : ℝ}

theorem actual_clock_inverse_norm (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (hF : ∀ t : ℝ,0<t → t≤1 → ContDiff ℝ 1 (F.force t))
    (u : ℝ) {k : NNReal} (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1)
    (x : E) (z : E×E) :
    let Φ := fun z => phi0 F hr hr1 u (x,z)
    IsUnit (fderiv ℝ Φ z) ∧ ‖inverseFibre Φ z‖≤(1-(k:ℝ))⁻¹ := by
  intro Φ
  let C := fun y : E×E => correction F hr hr1 u (x,y)
  have hC : ContDiff ℝ 1 C := (correction_contDiff F hr hr1 u hF one_ne_zero).comp
    (contDiff_const.prodMk contDiff_id)
  have hLC : LipschitzWith k C := by
    change LipschitzWith k (correction F hr hr1 u ∘ fun y : E×E => (x,y))
    simpa using hLip.comp ((LipschitzWith.const x).prodMk LipschitzWith.id)
  let D := fderiv ℝ C z
  have hd := (hC.differentiable one_ne_zero z).hasFDerivAt
  have hN : ‖D‖≤k := hd.le_of_lipschitz hLC
  have hks : (k:ℝ)<1 := by exact_mod_cast hk
  have hUnit : IsUnit (1-D) := isUnit_one_sub_of_norm_lt_one (x:=D) (hN.trans_lt hks)
  have he : fderiv ℝ Φ z = 1-D :=
    ((hasFDerivAt_id z).sub hd : HasFDerivAt Φ (1-D) z).fderiv
  let U : (E×E)≃L[ℝ](E×E) := ContinuousLinearEquiv.ofUnit hUnit.unit
  unfold inverseFibre
  rw [he,← hUnit.unit_spec,Ring.inverse_unit]
  exact ⟨hUnit.unit.isUnit,inverse_norm_bound U hks hN hUnit.unit_spec⟩

end Physical
end
end ColdStartV13.ClockInverseCaps
