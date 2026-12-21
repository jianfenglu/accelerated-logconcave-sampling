import Mathlib.Analysis.Complex.Exponential
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitCoefficientOmegaPrice
import ColdStartV13.V0808GainTableRowFinite
import ColdStartV13.V0808GainTailNumerics

/-! A coarse fixed-length bracket bound for the same paid gain
table. Unlike the sharp Ω price, this bound is only used on the
extreme sampled-length density tail and may be much larger. -/
namespace ColdStartV13.V0808GainTableRough
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledTableAddresses (Discrete scheduled_count_and_floor)
open ColdStartV13.VisitCoefficientOmegaPrice (table)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitCoefficientPrecisionCeiling (cap)
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (s : ℝ) :
    table C ht u Λ ζ s≤ENNReal.ofReal (C.q⁻¹^60)*Data.excess Λ ν := by
  let q := C.q⁻¹
  let K := Data.excess Λ ν
  have hq : 2≤q := V0808GainTailNumerics.two_le C
  have hq₁ : 1≤q := (by norm_num : (1:ℝ)≤2).trans hq
  have hq₀ : 0≤q := zero_le_one.trans hq₁
  have hL : (C.L:ℝ)≤q^3 := V0808GainTailNumerics.bits C
  have hL₀ : 0≤(C.L:ℝ) := Nat.cast_nonneg _
  have hP : endPoint C.L+2≤112*q^3 := by
    unfold endPoint
    linarith [one_le_pow₀ (n:=3) hq₁]
  have hPr₀ : 0≤endPoint C.L+2 := by unfold endPoint;positivity
  have ha : 0≤C.a := C.pars.1.le
  have hExp₁ : Real.exp 1≤3 := by
    have hAbs := Real.abs_exp_sub_one_le (x:=(1:ℝ)) (by norm_num)
    have hSub : Real.exp 1-1≤2*|(1:ℝ)| := (le_abs_self _).trans hAbs
    norm_num at hSub
    linarith
  have he3 : Real.exp 3≤27 := by
    have heq : Real.exp 3=(Real.exp 1)^3 := by
      simpa only [mul_one,Nat.cast_ofNat] using (Real.exp_nat_mul (1:ℝ) (3:ℕ))
    rw [heq]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) hExp₁ 3).trans_eq (by norm_num)
  have hbZ : 5*C.a*cap C≤q^13 := by
    have h600 : (600:ℝ)≤q^10 :=
      (by norm_num : (600:ℝ)≤2^10).trans (pow_le_pow_left₀ (by norm_num) hq _)
    unfold cap
    change 5*C.a*(120*q^3)≤_
    calc
      _≤5*1*(120*q^3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left C.pars.2.1 (by norm_num)) (by positivity)
      _=600*q^3 := by ring
      _≤q^10*q^3 := mul_le_mul_of_nonneg_right h600 (pow_nonneg hq₀ _)
      _=q^13 := by ring
  have hTau : C.tau≤ENNReal.ofReal (q^15) := by
    unfold Data.tau
    apply ENNReal.ofReal_le_ofReal
    have hExp : Real.exp (1-100*(C.L:ℝ))≤3 :=
      (Real.exp_le_exp.mpr (show 1-100*(C.L:ℝ)≤1 from by linarith only [hL₀])).trans hExp₁
    have h3360 : (3360:ℝ)≤q^12 :=
      (by norm_num : (3360:ℝ)≤2^12).trans (pow_le_pow_left₀ (by norm_num) hq _)
    calc
      _≤10*1*(112*q^3)*3 := by
        exact mul_le_mul (mul_le_mul
          (mul_le_mul_of_nonneg_left C.pars.2.1 (by norm_num)) hP hPr₀ (by norm_num))
          hExp (Real.exp_nonneg _) (by positivity)
      _=3360*q^3 := by ring
      _≤q^12*q^3 := mul_le_mul_of_nonneg_right h3360 (pow_nonneg hq₀ _)
      _=q^15 := by ring
  have hPref : C.pref≤ENNReal.ofReal (q^32) := by
    unfold Data.pref
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_one,←ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1)
      (by positivity : (0:ℝ)≤8*(endPoint (C.L:ℝ)+2)^2*Real.exp 3),
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
    apply ENNReal.ofReal_le_ofReal
    have hSq := pow_le_pow_left₀ hPr₀ hP 2
    have hConst : 3*(1+8*(112:ℝ)^2*27)≤q^26 :=
      (by norm_num : 3*(1+8*(112:ℝ)^2*27)≤2^26).trans (pow_le_pow_left₀ (by norm_num) hq _)
    have hq6 : 1≤q^6 := one_le_pow₀ hq₁
    calc
      _≤3*(1+8*(112*q^3)^2*27) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) (mul_le_mul
          (mul_le_mul_of_nonneg_left hSq (by norm_num : (0:ℝ)≤8)) he3 (Real.exp_nonneg _) (by positivity)))
          (by norm_num)
      _≤(3*(1+8*(112:ℝ)^2*27))*q^6 := by nlinarith only [hq6]
      _≤q^26*q^6 := mul_le_mul_of_nonneg_right hConst (pow_nonneg hq₀ _)
      _=q^32 := by ring
  have hRow (j : C.Idx) : C.bank ht u Λ ζ j s≤ENNReal.ofReal (q^48)*K := by
    have hz := (V0808GainTableRowFinite.row C ht u Λ ν hKL ζ j s).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hbZ) le_rfl)
    have hSum : q^13+q^15≤q^16 := by
      calc
        _≤q^15+q^15 := add_le_add (pow_le_pow_right₀ hq₁ (by decide : 13≤15)) le_rfl
        _=2*q^15 := by ring
        _≤q*q^15 := mul_le_mul_of_nonneg_right hq (pow_nonneg hq₀ _)
        _=q^16 := by ring
    calc
      _≤C.pref*(C.Z ht u Λ ζ j s+C.tau*K) := C.row_price ht u Λ ν hKL ζ j s
      _≤ENNReal.ofReal (q^32)*(ENNReal.ofReal (q^13)*K+ENNReal.ofReal (q^15)*K) :=
        mul_le_mul' hPref (add_le_add hz (mul_le_mul' hTau le_rfl))
      _≤ENNReal.ofReal (q^32)*(ENNReal.ofReal (q^16)*K) := by
        rw [←add_mul,←ENNReal.ofReal_add (pow_nonneg hq₀ _) (pow_nonneg hq₀ _)]
        exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hSum) le_rfl)
      _=_ := by
        rw [←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg hq₀ _)]
        congr 2
        ring
  have hWeight : ENNReal.ofReal (t^2)≤1 := ENNReal.ofReal_le_one.mpr
    (by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  have hCard : (Fintype.card C.Idx:ℝ≥0∞)≤ENNReal.ofReal (q^6) := by
    have hA : 1≤C.A := by have := C.hA;omega
    have hnc := (scheduled_count_and_floor hA C.k16 (s:=C.s) rfl).1
    rw [←ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have hQ : q=(C.n:ℝ)^C.k := by dsimp [q,Data.q,Precision.q,Data.n]; rw [inv_inv]
    have hR : (Fintype.card C.Idx:ℝ)≤4*q^4 := by rw [hQ]; exact_mod_cast hnc
    calc
      _≤4*q^4 := hR
      _≤q^2*q^4 := mul_le_mul_of_nonneg_right
        ((by norm_num : (4:ℝ)=(2:ℝ)^2).le.trans (pow_le_pow_left₀ (by norm_num) hq 2)) (pow_nonneg hq₀ 4)
      _=_ := by ring
  let M := ENNReal.ofReal (q^48)*K
  calc
    _≤(∑ _j : Discrete C.p C.H,M)+M := by
      exact add_le_add (Finset.sum_le_sum (fun i _=>hRow (some i)))
        ((mul_le_mul' hWeight (hRow none)).trans_eq (one_mul _))
    _=(Fintype.card C.Idx:ℝ≥0∞)*M := by
      simp only [Data.Idx,Fintype.card_option,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    _≤ENNReal.ofReal (q^6)*(ENNReal.ofReal (q^48)*K) := mul_le_mul' hCard le_rfl
    _≤_ := by
      rw [←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg hq₀ _),show q^6*q^48=q^54 by ring]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hq₁ (by decide : 54≤60))) le_rfl

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainTableRough.actual
end
end ColdStartV13.V0808GainTableRough
