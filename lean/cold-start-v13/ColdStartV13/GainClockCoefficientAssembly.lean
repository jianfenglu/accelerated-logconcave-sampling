import ColdStartV13.GainClockSecondBounded
import ColdStartV13.GainClockNativeMark
import ColdStartV13.GainClockInverseHSCap
import ColdStartV13.GainClockInverseAdjointCap
import ColdStartV13.GainClockKDerivative
import ColdStartV13.GainClockForceGradient
import ColdStartV13.GainAxisAdjointCoordinates

/-! Assemble exact tested Gaussian second-clock coefficients from
actual endpoint inverse calculus and the genuine scalar-force Hessian. -/
open Finset MeasureTheory ProbabilityTheory InnerProductSpace
namespace ColdStartV13.GainClockCoefficientAssembly
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GainClockSecondEnergy ColdStartV13.GainClockSecondBounded
open ColdStartV13.GainClockNativeMark ColdStartV13.GainClockInverseHSCap
open ColdStartV13.GainClockInverseAdjointCap ColdStartV13.GainClockKDerivative
open ColdStartV13.GainClockForceGradient ColdStartV13.GainAxisAdjointCoordinates

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι

omit [DecidableEq ι] in
private theorem vec_read_bound (L : W→L[ℝ]W) {b : ℝ} (hL : ‖L‖≤b) (z : W) :
    ‖L z‖^2≤b^2*‖z‖^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((L.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) 2

set_option maxHeartbeats 2200000 in
/-- All finite coefficient arrays come from the same real operators.
No second derivative growth of M is needed. The input- and
output-tested inverse differentiation prices are deliberately distinct
before applying their common bound. -/
theorem bounded_inverse_clock_mark (J I C M : W→W→L[ℝ]W) (q : W→ℝ)
    (hJ : Differentiable ℝ J) (hC : Differentiable ℝ C) (hM : ContDiff ℝ 2 M)
    (hq : ContDiff ℝ 3 q)
    (hJM : ∀ w,(J w).comp (M w)=-C w)
    (hIJ : ∀ w,(I w).comp (J w)=ContinuousLinearMap.id ℝ W)
    {b m d e g z : ℝ} (hb : 0≤b) (hm : 0≤m)
    (hI : ∀ w,‖I w‖≤b) (hOp : ∀ w,‖M w‖≤m)
    (hC₁ : ∀ w v,∑ l,‖fderiv ℝ C w (basisDir l) v‖^2≤d^2*‖v‖^2)
    (hJ₁ : ∀ w v,∑ l,‖fderiv ℝ J w (basisDir l) v‖^2≤e^2*‖v‖^2)
    (hC₂ : ∀ w v,∑ l,‖(fderiv ℝ C w (basisDir l)).adjoint v‖^2≤d^2*‖v‖^2)
    (hJ₂ : ∀ w v,∑ l,‖(fderiv ℝ J w (basisDir l)).adjoint v‖^2≤e^2*‖v‖^2)
    (hG : ∀ w,‖gradient q w‖≤g)
    (hZ : ∀ w,∑ l,‖fderiv ℝ (gradient q) w (basisDir l)‖^2≤z^2) :
    let δM := 2*b^2*(d^2+e^2*m^2)
    let Bk := m*g
    let Dk2 := 2*(m^2*z^2+δM*g^2)
    let E2 := δM*Bk^2
    let Γ := stdGaussian W
    (∫ p : W×W,(mark (mCoord M) (kCoord M q) p.1 p.2)^2 ∂(Γ.prod Γ)) ≤
      m^2*Bk^2+2*E2+4*m^2*Dk2 := by
  intro δM Bk Dk2 E2 Γ
  let k := fun w => (M w).adjoint (gradient q w)
  let Dk := Real.sqrt Dk2
  let Ek := Real.sqrt E2
  have hδ : 0≤δM := by unfold δM; positivity
  have hDk : Dk^2=Dk2 := Real.sq_sqrt (by dsimp [Dk2]; positivity)
  have hEk : Ek^2=E2 := Real.sq_sqrt (by dsimp [E2]; positivity)
  let read := fun (i j : ι)=> (PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι => ℝ) i).comp
    ((ContinuousLinearMap.apply ℝ W) (basisDir j))
  have hmi (i j : ι) : mCoord M i j = read i j ∘ M := rfl
  have hmC (i j : ι) : ContDiff ℝ 2 (mCoord M i j) := by
    rw [hmi]
    exact (read i j).contDiff.comp hM
  have hmiD (i j l : ι) (w : W) :
      partialD l (mCoord M i j) w = fderiv ℝ M w (basisDir l) (basisDir j) i := by
    unfold partialD
    have hd := (read i j).hasFDerivAt.comp w
      ((hM.differentiable (by norm_num) w).hasFDerivAt)
    rw [hmi,hd.fderiv]
    rfl
  have hGradC : ContDiff ℝ 2 (gradient q) := by
    let R := (toDual ℝ W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact R.contDiff.comp (hq.fderiv_right (by norm_num))
  have hk : ContDiff ℝ 2 k :=
    ((realAdjointCLM (ι:=ι)).contDiff.comp hM).clm_apply hGradC
  have hkEq (i : ι) : kCoord M q i=fun w=>k w i := by
    funext w
    exact (adjoint_gradient_coordinate (M w) q w i).symm
  have hkC (i : ι) : ContDiff ℝ 2 (kCoord M q i) := by
    rw [hkEq]
    exact (EuclideanSpace.proj i).contDiff.comp hk
  have hkD (i l : ι) (w : W) : partialD l (kCoord M q i) w=fderiv ℝ k w (basisDir l) i := by
    unfold partialD
    rw [hkEq]
    change fderiv ℝ ((EuclideanSpace.proj i) ∘ k) w (basisDir l) = _
    have hd := (EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp w
      ((hk.differentiable (by norm_num) w).hasFDerivAt)
    rw [hd.fderiv]
    rfl
  have hOpA (w : W) : ‖(M w).adjoint‖≤m := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hOp w
  have hkn (w : W) : ‖k w‖≤Bk :=
    (((M w).adjoint).le_opNorm _).trans
      (mul_le_mul (hOpA w) (hG w) (norm_nonneg _) hm)
  have hB (w : W) : (‖k w‖)^2≤Bk^2 := pow_le_pow_left₀ (norm_nonneg _) (hkn w) 2
  have hK (w : W) : (∑ j,(kCoord M q j w)^2)≤Bk^2 := by
    simp_rw [hkEq]
    change energy (fun j=>k w j)≤_
    rw [energy_coord_eq_sq_norm]
    exact hB w
  have hM' (w : W) (h : ι→ℝ) :
      (∑ i,(∑ j,mCoord M i j w*h j)^2)≤m^2*(∑ j,(h j)^2) := by
    let v : W := WithLp.toLp 2 h
    have hRow (i : ι) : (∑ j,mCoord M i j w*h j)=(M w v) i := by
      nth_rw 1 [← basisDir_sum v]
      simp [mCoord,v,map_sum,map_smul,smul_eq_mul,mul_comm]
    simp_rw [hRow]
    change energy (fun i => (M w v) i)≤m^2*energy (fun j=>v j)
    rw [energy_coord_eq_sq_norm,energy_coord_eq_sq_norm]
    exact vec_read_bound _ (hOp w) _
  have hMt (w : W) (h : ι→ℝ) :
      (∑ j,(∑ i,mCoord M i j w*h i)^2)≤m^2*(∑ i,(h i)^2) := by
    let v : W := WithLp.toLp 2 h
    have hRow (j : ι) : (∑ i,mCoord M i j w*h i)=((M w).adjoint v) j := by
      simpa [mCoord,v,mul_comm] using (adjoint_coordinate_sum (M w) v j).symm
    simp_rw [hRow]
    change energy (fun j => ((M w).adjoint v) j)≤m^2*energy (fun j=>v j)
    rw [energy_coord_eq_sq_norm,energy_coord_eq_sq_norm]
    exact vec_read_bound _ (hOpA w) _
  have hD (w : W) : (∑ j,∑ l,(partialD l (kCoord M q j) w)^2)≤Dk^2 := by
    have hs := inverse_variation_adjoint_hs J I C M w (gradient q w) (hJ w) (hC w)
      (hM.differentiable (by norm_num) w) hJM (hIJ w) (hI w) (hOp w)
      (hC₂ w _) (hJ₂ w _)
    have hgg : ‖gradient q w‖^2≤g^2 := pow_le_pow_left₀ (norm_nonneg _) (hG w) 2
    have hOut : ∑ l,‖(fderiv ℝ M w (basisDir l)).adjoint (gradient q w)‖^2≤
        (Real.sqrt (δM*g^2))^2 := by
      rw [Real.sq_sqrt (by positivity : 0≤δM*g^2)]
      exact hs.trans (mul_le_mul_of_nonneg_left hgg hδ)
    have hh := derivative_adjoint_product_hs M (gradient q) w
      (hM.differentiable (by norm_num) w) (hGradC.differentiable (by norm_num) w)
      (hOp w) (hZ w) hOut
    rw [Real.sq_sqrt (by positivity : 0≤δM*g^2)] at hh
    simp_rw [hkD]
    rw [sum_comm,hDk]
    have he (l : ι) : ∑ i,(fderiv ℝ k w (basisDir l) i)^2 =
        ‖fderiv ℝ k w (basisDir l)‖^2 := energy_coord_eq_sq_norm _
    simp_rw [he]
    exact hh
  have hE (w : W) : (∑ i,∑ l,(∑ j,partialD l (mCoord M i j) w*kCoord M q j w)^2)≤Ek^2 := by
    have hr (i l : ι) : (∑ j,partialD l (mCoord M i j) w*kCoord M q j w) =
        fderiv ℝ M w (basisDir l) (k w) i := by
      simp_rw [hmiD,hkEq]
      let L := fderiv ℝ M w (basisDir l)
      change (∑ j,L (basisDir j) i*k w j)=L (k w) i
      nth_rw 2 [← basisDir_sum (k w)]
      simp [map_sum,map_smul,smul_eq_mul,mul_comm]
    simp_rw [hr]
    rw [hEk]
    have h := inverse_variation_tested_hs J I C M w (k w) (hJ w) (hC w)
      (hM.differentiable (by norm_num) w) hJM (hIJ w) hb (hI w) (hOp w)
      (hC₁ w _) (hJ₁ w _)
    exact h.trans (mul_le_mul_of_nonneg_left (hB w) hδ)
  have h := second_clock_from_coefficient_caps_bounded _ _ hmC hkC m Bk Dk Ek hM' hMt hK hD hE
  rwa [hDk,hEk] at h

end
end ColdStartV13.GainClockCoefficientAssembly
