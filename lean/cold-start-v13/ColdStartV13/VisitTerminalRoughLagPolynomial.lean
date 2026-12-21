import ColdStartV13.VisitCoefficientLocalNativePrice
import ColdStartV13.VisitCoefficientInitialNativePrice
import ColdStartV13.VisitCoefficientPrecisionCeiling
namespace ColdStartV13.VisitTerminalRoughLagPolynomial
open Real
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitCoefficientLocalNativePrice (mulC bareC)
open ColdStartV13.VisitCoefficientInitialNativePrice (scoreCoeff)
open ColdStartV13.VisitCoefficientPrecisionCeiling (cap)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 780000

/-- Explicit monomials from the native local lag and initial score bills.
Only lag and initial score are used for the terminal corrected-score
pair. The distinct skew velocity and residual need not be charged here. -/
theorem scalar {b a:ℝ}(hb:2≤b)(ha:0≤a)(ha₁:a≤1):
    let X:=(10000*b^8)^2*a*4
    let Y:=16*(12*(2:ℝ)^30*b^9)^2*(1+120*b^3+3)*a
    let Z:=(2+1792*b^5)^2*a
    3*(X+Y)≤b^110 ∧ 3*(6*Z+Y)≤b^110:=by
  intro X Y Z
  have hb₀:0≤b:=by linarith
  have hb₁:1≤b:=by linarith
  have cp(n:ℕ): (2:ℝ)^n≤b^n:=pow_le_pow_left₀ (by norm_num) hb n
  have pp (m n:ℕ)(h:m≤n):b^m≤b^n:=pow_le_pow_right₀ hb₁ h
  have c2:2≤b:=hb
  have c3:(3:ℝ)≤b^2:=(by norm_num : (3:ℝ)≤2^2).trans (cp 2)
  have c4:(4:ℝ)≤b^2:=(by norm_num : (4:ℝ)≤2^2).trans (cp 2)
  have c6:(6:ℝ)≤b^3:=(by norm_num : (6:ℝ)≤2^3).trans (cp 3)
  have c12:(12:ℝ)≤b^4:=(by norm_num : (12:ℝ)≤2^4).trans (cp 4)
  have c16:(16:ℝ)≤b^4:=(by norm_num : (16:ℝ)≤2^4).trans (cp 4)
  have c120:(120:ℝ)≤b^7:=(by norm_num : (120:ℝ)≤2^7).trans (cp 7)
  have c1792:(1792:ℝ)≤b^11:=(by norm_num : (1792:ℝ)≤2^11).trans (cp 11)
  have c10000:(10000:ℝ)≤b^14:=(by norm_num : (10000:ℝ)≤2^14).trans (cp 14)
  have mass:10000*b^8≤b^22:=by
    calc
      _≤b^14*b^8:=mul_le_mul_of_nonneg_right c10000 (by positivity)
      _=b^22:=by rw [←pow_add]
  have capUp:1+120*b^3+3≤b^11:=by
    have c:(120:ℝ)*b^3≤b^10:=by
      calc
        _≤b^7*b^3:=mul_le_mul_of_nonneg_right c120 (by positivity)
        _=b^10:=by rw [←pow_add]
    have t:4≤b^10:=c4.trans (pp 2 10 (by norm_num))
    calc
      _≤2*b^10:=by linarith only [c,t]
      _≤b*b^10:=mul_le_mul_of_nonneg_right c2 (by positivity)
      _=b^11:=(mul_comm _ _).trans (pow_succ b 10).symm
  have Hp:12*(2:ℝ)^30*b^9≤b^43:=by
    calc
      _≤b^4*b^30*b^9:=mul_le_mul_of_nonneg_right
        (mul_le_mul c12 (cp 30) (by positivity) (by positivity)) (by positivity)
      _=b^43:=by rw [←pow_add,←pow_add]
  have hc:2+1792*b^5≤b^17:=by
    have e:1792*b^5≤b^16:=by
      calc
        _≤b^11*b^5:=mul_le_mul_of_nonneg_right c1792 (by positivity)
        _=b^16:=by rw [←pow_add]
    have e':2≤b^16:=c2.trans ((by rw [pow_one] : b≤b^1).trans (pp 1 16 (by decide)))
    calc
      _≤2*b^16:=by linarith only [e,e']
      _≤b*b^16:=mul_le_mul_of_nonneg_right c2 (by positivity)
      _=b^17:=(mul_comm _ _).trans (pow_succ b 16).symm
  have xs:X≤b^46:=by
    have h:(10000*b^8)^2≤b^44:=
      (pow_le_pow_left₀ (by positivity) mass 2).trans_eq (by rw [←pow_mul])
    calc
      _≤b^44*1*b^2:=mul_le_mul (mul_le_mul h ha₁ ha (by positivity)) c4 (by norm_num) (by positivity)
      _=b^46:=by rw [mul_one,←pow_add]
  have ys:Y≤b^101:=by
    have hs:(12*(2:ℝ)^30*b^9)^2≤b^86:=
      (pow_le_pow_left₀ (by positivity) Hp 2).trans_eq (by rw [←pow_mul])
    calc
      _≤b^4*b^86*b^11*1:=mul_le_mul (mul_le_mul
        (mul_le_mul c16 hs (by positivity) (by positivity)) capUp (by positivity) (by positivity))
          ha₁ ha (by positivity)
      _=b^101:=by rw [mul_one,←pow_add,←pow_add]
  have zs:6*Z≤b^37:=by
    have h:(2+1792*b^5)^2≤b^34:=
      (pow_le_pow_left₀ (by positivity) hc 2).trans_eq (by rw [←pow_mul])
    calc
      _≤b^3*(b^34*1):=mul_le_mul c6 (mul_le_mul h ha₁ ha (by positivity)) (by positivity) (by positivity)
      _=b^37:=by rw [mul_one,←pow_add]
  have mix (u : ℝ) (nu:0≤u) (hu:u≤b^101) : 3*(u+Y)≤b^110:=by
    calc
      _≤b^2*(b^101+b^101):=mul_le_mul c3 (add_le_add hu ys) (add_nonneg nu (by dsimp [Y];positivity)) (by positivity)
      _≤b^2*(b*b^101):=mul_le_mul_of_nonneg_left (by
        rw [←two_mul];exact mul_le_mul_of_nonneg_right c2 (by positivity)) (by positivity)
      _=b^104:=calc
        b^2*(b*b^101)=b^2*(b^1*b^101):=by rw [pow_one]
        _=b^104:=by rw [←pow_add,←pow_add]
      _≤_:=pp 104 110 (by decide)
  exact ⟨mix X (by dsimp [X];positivity) (xs.trans (pp 46 101 (by decide))),
    mix (6*Z) (by dsimp [Z];positivity) (zs.trans (pp 37 101 (by decide)))⟩

theorem qInv_ge_two {d:ℕ}(C:Data d):2≤C.q⁻¹:=by
  have kk:2≤C.k:=by have hk:=C.k16;omega
  have aa:1≤C.A:=by have hA:=C.hA;omega
  have hb:(2:ℝ)≤C.k:=by exact_mod_cast kk
  have hk:(1:ℝ)≤C.k:=by linarith
  have z:1≤C.A*4*C.k:=by
    exact Nat.mul_le_mul (Nat.mul_le_mul aa (by decide:1≤4)) (by omega:1≤C.k)
  dsimp [Data.q,Precision.q,Precision.n,Precision.M₀]
  rw [inv_inv]
  push_cast
  simp only [←pow_mul]
  exact hb.trans (le_self_pow₀ hk (by omega))

theorem native {d:ℕ}(C:Data d):
    mulC C 1 (cap C) .lag≤ENNReal.ofReal ((C.q⁻¹)^110) ∧
    scoreCoeff C (cap C)≤ENNReal.ofReal ((C.q⁻¹)^110):=by
  let b:=C.q⁻¹
  have hb:2≤b:=qInv_ge_two C
  have na:=C.pars.1.le
  have ha:=C.pars.2.1
  let X:=(10000*b^8)^2*C.a*4
  let Y:=16*(12*(2:ℝ)^30*b^9)^2*(1+120*b^3+3)*C.a
  let Z:=(2+1792*b^5)^2*C.a
  have nx:0≤X:=by dsimp [X];positivity
  have ny:0≤Y:=by dsimp [Y];positivity
  have nz:0≤Z:=by dsimp [Z];positivity
  have eY:VisitCoefficientScaledPricing.scale (12*VisitScheduledInverseScore.priceC C.q) C.a (cap C) 2=Y:=by
    unfold VisitCoefficientScaledPricing.scale VisitScheduledInverseScore.priceC cap Y b
    ring
  have hs:=scalar hb na ha
  constructor
  · simp only [mulC,bareC,mul_one]
    rw [eY,show (2:ℝ)^2=4 by norm_num]
    change 3*(ENNReal.ofReal X+ENNReal.ofReal Y)≤_
    rw [←ENNReal.ofReal_add nx ny,show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,
      ←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤3)]
    exact ENNReal.ofReal_le_ofReal hs.1
  · unfold scoreCoeff
    rw [eY]
    change 3*(6*ENNReal.ofReal Z+ENNReal.ofReal Y)≤_
    rw [show (6:ℝ≥0∞)=ENNReal.ofReal (6:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤6),
      ←ENNReal.ofReal_add (mul_nonneg (by norm_num) nz) ny,
      show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤3)]
    exact ENNReal.ofReal_le_ofReal hs.2
end
end ColdStartV13.VisitTerminalRoughLagPolynomial
#print axioms ColdStartV13.VisitTerminalRoughLagPolynomial.native
