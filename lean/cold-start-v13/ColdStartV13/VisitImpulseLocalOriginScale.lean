import ColdStartV13.VisitCoefficientTreeOriginArithmetic
import Mathlib.Analysis.Complex.ExponentialBounds
/-! Exact dyadic margin to absorb the real-law opening cross-term
against 3p times the original conditional KL, with no new ξ premise. -/
namespace ColdStartV13.VisitImpulseLocalOriginScale
open Real
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientPhysicalDyadic
noncomputable section
variable {d:ℕ}

theorem xi_floor (C:Data d) : (base C)⁻¹^10≤Precision.ξ C.A C.k C.κ:=by
  let ε:ℝ:=(base C)⁻¹
  let m:ℝ:=Precision.m C.A C.k C.κ
  let D:ℝ:=base C
  have ha:0<C.a:=C.pars.1
  have hk:0<C.κ:=zero_lt_one.trans_le C.hk
  have hDen:0<(C.κ+C.a)/C.a:=by positivity
  have hlog:log (C.κ*(1+C.a⁻¹))≤6*(C.L:ℝ):=
    (ColdStartV13.ModerateInitializationBudget.selected_start_parameters C.hA C.hk C.hku).2.2.2
  have hL:1≤C.L:=C.pars.2.2
  have hD:2≤D:=by
    unfold D base
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hL
  have hD₀:0<D:=(by norm_num:(0:ℝ)<2).trans_le hD
  have h₂:ε≤1/2:=by
    simpa only [one_div] using (inv_le_inv₀ hD₀ (by norm_num:(0:ℝ)<2)).2 hD
  have hε₀:0≤ε:=inv_nonneg.mpr hD₀.le
  have hExp6:exp 6≤(2:ℝ)^10:=by
    have hh:exp (6:ℝ)=(exp 1)^6:=by
      simpa only [mul_one,Nat.cast_ofNat] using (Real.exp_nat_mul (1:ℝ) (6:ℕ))
    rw [hh]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 6).trans (by norm_num)
  have hDpow:D^10=((2:ℝ)^10)^C.L:=by
    unfold D base
    rw [←pow_mul,←pow_mul,Nat.mul_comm C.L 10]
  have hExp:exp (6*(C.L:ℝ))≤D^10:=by
    rw [mul_comm (6:ℝ) (C.L:ℝ),Real.exp_nat_mul,hDpow]
    exact pow_le_pow_left₀ (Real.exp_pos 6).le hExp6 _
  have hkap:C.κ*(1+C.a⁻¹)≤exp (6*(C.L:ℝ)):=
    (Real.log_le_iff_le_exp (by positivity)).mp hlog
  have hleft:(C.κ+C.a)/C.a≤C.κ*(1+C.a⁻¹):=by
    rw [add_div,div_self ha.ne',div_eq_mul_inv,mul_add,mul_one]
    linarith only [C.hk]
  have hfull:ε^10≤m:=by
    have hh: (D^10)⁻¹≤((C.κ+C.a)/C.a)⁻¹:=
      (inv_le_inv₀ (pow_pos hD₀ _) hDen).2 (hleft.trans (hkap.trans hExp))
    simpa only [m,Precision.m,Data.a,ε,inv_pow,inv_div] using hh
  have hm:0≤m:=(pow_nonneg hε₀ 10).trans hfull
  have hs:ε^5≤sqrt m:=by
    have hsq: (ε^5)^2≤(sqrt m)^2:=by
      rw [sq_sqrt hm,←pow_mul]
      exact hfull
    by_contra hne
    have ht:sqrt m<ε^5:=lt_of_not_ge hne
    exact (not_lt_of_ge hsq) (pow_lt_pow_left₀ ht (sqrt_nonneg _) (by decide:2≠0))
  have hε5:ε^5≤1/32:=by
    exact (pow_le_pow_left₀ hε₀ h₂ 5).trans (by norm_num)
  change ε^10≤(1/32:ℝ)*sqrt m
  calc ε^10=ε^5*ε^5:=by rw [←pow_add]
       _≤(1/32:ℝ)*ε^5:=mul_le_mul_of_nonneg_right hε5 (pow_nonneg hε₀ _)
       _≤_:=mul_le_mul_of_nonneg_left hs (by norm_num)

theorem pair_coeff (C:Data d):
    (base C)⁻¹^12≤C.a*(base C)⁻¹^2 ∧
      (base C)⁻¹^12≤C.a*Precision.ξ C.A C.k C.κ:=by
  let ε:ℝ:=(base C)⁻¹
  have hD:1≤base C:=by unfold base; exact one_le_pow₀ (by norm_num)
  have hε₀:0≤ε:=inv_nonneg.mpr (zero_le_one.trans hD)
  have hε₁:ε≤1:=inv_le_one_of_one_le₀ hD
  have hεa:ε≤C.a:=VisitCoefficientZeroOriginAbsorption.epsilon_le_a C
  have hξ:ε^10≤Precision.ξ C.A C.k C.κ:=xi_floor C
  refine ⟨?_,?_⟩
  · calc ε^12≤ε^3:=pow_le_pow_of_le_one hε₀ hε₁ (by decide)
         _=ε*ε^2:=by ring
         _≤_:=mul_le_mul_of_nonneg_right hεa (sq_nonneg _)
  · calc ε^12≤ε^11:=pow_le_pow_of_le_one hε₀ hε₁ (by decide)
         _=ε*ε^10:=by ring
         _≤_:=mul_le_mul hεa hξ (pow_nonneg hε₀ _) C.pars.1.le
end
end ColdStartV13.VisitImpulseLocalOriginScale
#print axioms ColdStartV13.VisitImpulseLocalOriginScale.xi_floor
#print axioms ColdStartV13.VisitImpulseLocalOriginScale.pair_coeff

