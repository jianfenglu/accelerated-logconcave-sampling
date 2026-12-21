import ColdStartV13.VisitFreshPhysicalSkewCaps
import ColdStartV13.VisitFreshMomentPrices
import Mathlib.Analysis.Complex.ExponentialBounds
namespace ColdStartV13.VisitFreshSkewPolynomial
open ColdStartV13.ClockActualIdealJointBanks ColdStartV13.ClockActualAxisWeightedEndpoints
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitFreshPhysicalSkewCaps ColdStartV13.GaussianSobolev
open Set Real MeasureTheory ProbabilityTheory
noncomputable section

private theorem aps {a r s R : ℝ} (hr : 0<r) (hR : 0<R) (hR' : sqrt (1-s^2)=R) :
    (axisPrice a r s (some ()) 0).1=16*a*r^2*s ∧
    (axisPrice a r s none 0).1=16*a*r*s ∧
    (axisPrice a r s (some ()) 1).1=512*a*r^2*s/R ∧
    (axisPrice a r s none 1).1=512*a*r*s/R := by
  simp [axisPrice,units,hR']
  constructor
  · field_simp [hr.ne']
  constructor
  · ring
  · field_simp [hr.ne',hR.ne']
    ring

/-- The differential raw-skew budget loses only d³/R.  The inverse
entering radius from the center material axis cancels algebraically. -/
theorem dm {a r s R : ℝ} (ha : 0≤a) (ha1 : a≤1) (hr : 0<r) (hr1 : r≤1)
    (hs : 0≤s) (hs1 : s≤1) (hR : 0<R) (hR' : sqrt (1-s^2)=R) (d : ℕ) :
    dmCap d a r s ≤ 207360*(d:ℝ)^3/R := by
  obtain ⟨_,c0,a1,c1⟩ := aps (a:=a) hr hR hR'
  let j := exp (a*r^2*s)
  have hm2 := pow_le_one₀ hr.le hr1 (n:=2)
  have hj : j≤3 := (exp_le_exp.mpr ((mul_le_of_le_one_right (mul_nonneg ha (sq_nonneg _)) hs1).trans
    ((mul_le_of_le_one_right ha hm2).trans ha1))).trans exp_one_lt_three.le
  have hjp : 0≤j := (exp_pos _).le
  have ar : 0≤a*r := mul_nonneg ha hr.le
  have ar2 : 0≤a*r^2 := mul_nonneg ha (sq_nonneg _)
  have h1 : a*r*s≤1 := (mul_le_of_le_one_right ar hs1).trans ((mul_le_of_le_one_right ha hr1).trans ha1)
  have h2 : a*r^2*s≤1 := (mul_le_of_le_one_right ar2 hs1).trans ((mul_le_of_le_one_right ha hm2).trans ha1)
  have h0 : (axisPrice a r s none 0).1≤16 := by rw [c0]; linarith only [mul_le_mul_of_nonneg_left h1 (show (0:ℝ)≤16 by norm_num)] 
  have haP : (axisPrice a r s (some ()) 1).1≤512/R := by rw [a1]; gcongr;linarith only [mul_le_mul_of_nonneg_left h2 (show (0:ℝ)≤512 by norm_num)]
  have hcP : (axisPrice a r s none 1).1≤512/R := by rw [c1];gcongr;linarith only [mul_le_mul_of_nonneg_left h1 (show (0:ℝ)≤512 by norm_num)]
  have ca : 0≤(axisPrice a r s (some ()) 1).1 := by rw [a1];positivity
  have cb : 0≤(axisPrice a r s none 0).1 := by rw [c0];positivity
  have cc : 0≤(axisPrice a r s none 1).1 := by rw [c1];positivity
  let A := (axisPrice a r s (some ()) 1).1
  let B := (axisPrice a r s none 0).1
  let C := (axisPrice a r s none 1).1
  have he : dmCap d a r s=(d:ℝ)^3*((j+2)*C+(j+2)^2*A*B) := by
    dsimp [dmCap,sv1,js,jl,jr,pa,pc,j,A,B,C]
    ring
  rw [he]
  calc _ ≤ (d:ℝ)^3*((3+2)*(512/R)+(3+2)^2*(512/R)*16) := by dsimp [A,B,C];gcongr
       _ = _ := by ring

/-- The physical velocity and its derivative have uniform numerical
polynomial growth, including as the entering radius tends to zero. -/
theorem caps {a r s R c : ℝ} (ha : 0≤a) (ha1 : a≤1) (hr : 0<r) (hr1 : r≤1)
    (hs : 0≤s) (hs1 : s≤1) (hR : 0<R) (hR' : sqrt (1-s^2)=R) (hc : 0≤c) (hc1 : c≤1) (d : ℕ) :
    fieldPrice d a r s c ≤ 6+3*VisitFreshMomentPrices.price (Module.finrank ℝ (V (Fin d))) 1 ∧
    derivPrice d a r s c ≤ 6+207360*(d:ℝ)^3/R := by
  let γ := stdGaussian (V (Fin d))
  have h1 : a*r^2*s ≤1 := ((mul_le_of_le_one_right (mul_nonneg ha (sq_nonneg _)) hs1).trans
    ((mul_le_of_le_one_right ha (pow_le_one₀ hr.le hr1)).trans ha1))
  have h2 : r*a*s≤1 := (mul_le_of_le_one_right (mul_nonneg hr.le ha) hs1).trans ((mul_le_of_le_one_right hr.le ha1).trans hr1)
  have e1 := (exp_le_exp.mpr h1).trans exp_one_lt_three.le
  have e2 := (exp_le_exp.mpr h2).trans exp_one_lt_three.le
  have hM := mul_le_mul e1 h2 (by positivity) (by norm_num : (0:ℝ)≤3)
  have hl := mul_le_mul ha1 e2 (exp_pos _).le zero_le_one
  let m := ∫ z : V (Fin d), ‖z‖ ∂γ
  let k := VisitFreshMomentPrices.price (Module.finrank ℝ (V (Fin d))) 1
  have hM0 : 0≤m := integral_nonneg (fun _=>norm_nonneg _)
  have hid : Integrable (fun z : V (Fin d)=>‖z‖) γ := (IsGaussian.integrable_id (μ:=γ)).norm
  have hm : m≤k := by
    have h := VisitFreshMomentPrices.scalar (E:=V (Fin d)) 1
    rw [show (fun z : V (Fin d)=>(1+‖z‖)^1)=fun z=>1+‖z‖ from funext (fun _=>pow_one _),
      integral_add (integrable_const _) hid,integral_const] at h
    simpa [γ,m,k] using (le_trans (show m≤(1:ℝ)+m by linarith) (by simpa [γ,m,k] using h : 1+m≤k))
  have hdb := dm ha ha1 hr hr1 hs hs1 hR hR' d
  constructor
  · change c*(exp (a*r^2*s)*(r*a*s)+a*exp (r*a*s)*(1+m))≤6+3*k
    calc _ ≤ 1*((3*1)+(1*3)*(1+k)) := by gcongr
         _ = _ := by ring
  · change c*(exp (a*r^2*s)*(r*a*s)+dmCap d a r s+a*exp (r*a*s))≤_
    calc _ ≤ 1*(3*1+(207360*(d:ℝ)^3/R)+(1*3)) := by
           exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hM hdb) hl) hc).trans
             (mul_le_mul_of_nonneg_right hc1 (by positivity))
         _ = _ := by ring
#print axioms dm
#print axioms caps
end
end ColdStartV13.VisitFreshSkewPolynomial
