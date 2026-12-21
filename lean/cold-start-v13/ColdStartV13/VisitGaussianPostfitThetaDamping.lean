import ColdStartV13.VisitGaussianPostfitThetaReader

open private ColdStartV13.VisitCoefficients.thetaG_bound from ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitGaussianPostfitThetaDamping
open Set Finset
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientLocalCPrecision
open ColdStartV13.VisitShift ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableBounds
noncomputable section
variable {d:ℕ}

/-- This is the actual l¹ budget on the vertical coefficients, obtained
by bounding each coordinate of the published Euclidean row. -/
theorem grow (C:Data d) {r u c:ℝ} (hr:0<r) (hr1:r≤1) (hu:u∈Icc (0:ℝ) 1) (hc:c∈Icc (0:ℝ) 1):
    (∑j:Cube C.p,|thetaG C.p r (1/2) (C.q^2) C.L u c j|)≤rowBound C.p C.q:=by
  let ψ:ℝ:=(C.q^2)^2/(C.L:ℝ)
  have hL:2≤(C.L:ℝ):=C.frame.L_floor
  have hL0:0<(C.L:ℝ):=by linarith only [hL]
  let M:ℝ:=↑(2^C.p:ℕ)
  have hp:1≤M:=by
    dsimp only [M]
    exact_mod_cast Nat.one_le_pow C.p 2 (by decide)
  have hs:1≤Real.sqrt M:=by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hp
  have hq:C.q^2≤(1:ℝ):=C.frame.q_ceil.trans (by norm_num)
  have hq4:C.q^4≤(1:ℝ):=by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_le_one₀ (sq_nonneg C.q) hq
  have hψ1:ψ≤1:=by
    dsimp [ψ]
    rw [←pow_mul,show (2:ℕ)*2=4 by decide]
    exact (div_le_one hL0).2 (hq4.trans (by linarith only [hL]))
  have H:=ColdStartV13.VisitCoefficients.thetaG_bound (p:=C.p) (R:=C.q^2) hr.le
    (show (0:ℝ)≤1/2 by norm_num) hL0 hu hc
  have A:16/M≤16:=div_le_self (by norm_num) hp
  have B:16/Real.sqrt M≤16:=div_le_self (by norm_num) hs
  have C₁:r*ψ≤1:=(mul_le_of_le_one_right hr.le hψ1).trans hr1
  have Hrow:normRow (thetaG C.p r (1/2) (C.q^2) C.L u c)≤24:=by
    refine H.trans ((add_le_add (mul_le_mul_of_nonneg_left A (by norm_num))
      (mul_le_mul C₁ B (by positivity) (by norm_num))).trans_eq ?_)
    norm_num
  have H24:(24:ℝ)≤112/C.q^4:=by
    refine (le_div_iff₀ (pow_pos C.frame.q_pos 4)).2 ?_
    linarith only [hq4]
  unfold rowBound
  exact (sum_le_sum (fun j _=>((abs_coordinate_le_row _ j).trans Hrow).trans H24)).trans_eq
    (by simp)

/-- Feedback on either full Θ coordinate, at any real cube point. -/
theorem damp (C:Data d) (w e:ℝ) (hb:w≤rowBound C.p C.q) (he:0≤e):
    w*(C.a*(e/(1-C.a*rowBound C.p C.q)))≤e/3:=by
  have hCon:= (frame_price C).2.2
  have hDen:0<1-C.a*rowBound C.p C.q:=by linarith only [hCon]
  have hwa:C.a*w≤1/4:=(mul_le_mul_of_nonneg_left hb C.pars.1.le).trans hCon
  rw [show w*(C.a*(e/(1-C.a*rowBound C.p C.q)))=
      (C.a*w*e)/(1-C.a*rowBound C.p C.q) by ring]
  apply (div_le_iff₀ hDen).2
  nlinarith only [mul_le_mul_of_nonneg_right hwa he,mul_le_mul_of_nonneg_right hCon he]
end
end ColdStartV13.VisitGaussianPostfitThetaDamping

#print axioms ColdStartV13.VisitGaussianPostfitThetaDamping.grow
#print axioms ColdStartV13.VisitGaussianPostfitThetaDamping.damp
