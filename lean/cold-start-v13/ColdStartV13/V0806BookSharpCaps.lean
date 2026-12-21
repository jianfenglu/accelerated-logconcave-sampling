import ColdStartV13.V0806BookScore
import ColdStartV13.VisitTerminalAllMarkOmega
import ColdStartV13.VisitTerminalNativeOrigin
import ColdStartV13.VisitCoefficientZeroOriginAbsorption
import ColdStartV13.VisitTerminalAllMarkPolynomial

namespace ColdStartV13.V0806BookSharpCaps
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitTerminalAllMarkOmega (charge budget localPolynomial)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.VisitTerminalNativeTail (Kex)
open ColdStartV13.VisitTerminalCrudeBill (localCap)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.V0806BookScore (factor)
open scoped ENNReal
noncomputable section
variable {d : ℕ}

def sharp (b : ℝ) := ENNReal.ofReal (b^12)*(charge b⁻¹+1+
  4*ENNReal.ofReal (localPolynomial b⁻¹)*Data.pricePolynomial b)

def rough (b : ℝ) := ENNReal.ofReal (b^12)*(ENNReal.ofReal (b^567)+2+4*ENNReal.ofReal (b^560))

theorem count (C : Data d) (n : ℕ) (hn : n≤C.k) : factor n≤ENNReal.ofReal (C.q⁻¹^12) := by
  apply ENNReal.ofReal_le_ofReal
  let b := C.q⁻¹
  have hb : 2≤b := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  have hA : 1≤C.A := by have := C.hA; omega
  have hN : (n:ℝ)≤b := (by exact_mod_cast hn : (n:ℝ)≤C.k).trans
    (VisitScheduledAccuracy.schedule_depth_le_inverse_q C.k16 hA)
  have h₈ : (8:ℝ)≤b^3 := calc
    (8:ℝ)=(2:ℝ)^3 := by norm_num
    _≤b^3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hb 3
  have hx : 8*b≤b^4 := by rw [show b^4=b^3*b from pow_succ b 3]; exact mul_le_mul_of_nonneg_right h₈ (by linarith)
  have h₁ : (3*(n:ℝ)+2)≤b^4 := (by linarith : 3*(n:ℝ)+2≤8*b).trans hx
  have h₂ : (2*(2+2*(n:ℝ)))≤b^4 := (by linarith : 2*(2+2*(n:ℝ))≤8*b).trans hx
  calc
    _≤b^4*(b^4)^2 := mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ 2) (sq_nonneg _) (by positivity)
    _=_ := by rw [←pow_mul,←pow_add]

theorem join (C : Data d) (n : ℕ) (hn : n≤C.k) (step : ℕ) (Λ : Measure (Space d×Space d))
    [IsProbabilityMeasure Λ] (ν : Measure (Space d)) (I : ℝ≥0∞) :
    let K := ENNReal.ofReal (((2:ℝ)^C.L)⁻¹^4)
    let A := ENNReal.ofReal C.a
    let T := budget C step Λ ν I
    factor n*(charge C.q*A*T+(2*K+(4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a))*bill C step Λ ν I))
      ≤sharp C.q⁻¹*A*T ∧
    factor n*(ENNReal.ofReal (C.q⁻¹^567)*(1+Kex Λ ν)+(2*K+4*localCap C .lag*Kex Λ ν))
      ≤rough C.q⁻¹*(1+Kex Λ ν) := by
  intro K A T
  have hε : ENNReal.ofReal ((base C)⁻¹^2)=ENNReal.ofReal (Precision.ε₀ C.A C.k)^2 := by
    rw [VisitCoefficientInitialFitOrigin.actual_epsilon,
      ENNReal.ofReal_pow (show 0≤(base C)⁻¹ from by unfold base; positivity)]
  have hAnchor : 2*K≤A*T := VisitCoefficientZeroOriginAbsorption.anchor C T
    (hε.le.trans (self_le_add_left _ _))
  have hK : K≤1 := by
    apply (ENNReal.ofReal_le_ofReal _).trans_eq ENNReal.ofReal_one
    exact pow_le_one₀ (inv_nonneg.mpr (by positivity)) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have hPoly : ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a)=
      ENNReal.ofReal (localPolynomial C.q)*A := ENNReal.ofReal_mul' C.pars.1.le
  have hB : bill C step Λ ν I=Data.pricePolynomial C.q⁻¹*T := rfl
  constructor
  · rw [hPoly,hB]
    refine (mul_le_mul' (count C n hn) (add_le_add le_rfl (add_le_add hAnchor le_rfl))).trans_eq ?_
    unfold sharp
    rw [inv_inv]
    ring
  · have hL : localCap C .lag≤ENNReal.ofReal (C.q⁻¹^560) := (VisitTerminalAllMarkPolynomial.individual C).1 _
    let G := 1+Kex Λ ν
    have hg : Kex Λ ν≤G := self_le_add_left _ _
    have h1 : 1≤G := le_self_add
    have h2 : 2*K≤2*G := mul_le_mul' le_rfl (hK.trans h1)
    have h4 : 4*localCap C .lag*Kex Λ ν≤4*ENNReal.ofReal (C.q⁻¹^560)*G :=
      mul_le_mul' (mul_le_mul' le_rfl hL) hg
    refine (mul_le_mul' (count C n hn) (add_le_add le_rfl (add_le_add h2 h4))).trans_eq ?_
    unfold rough
    ring

#print axioms count
#print axioms join
end
end ColdStartV13.V0806BookSharpCaps
